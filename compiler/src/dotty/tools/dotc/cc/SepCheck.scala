package dotty.tools
package dotc
package cc
import ast.tpd
import collection.mutable

import core.*
import Symbols.*, Types.*, Flags.*, Contexts.*, Names.*, Decorators.*
import CaptureSet.{Refs, emptyRefs, HiddenSet}
import NameKinds.WildcardParamName
import config.Printers.capt
import StdNames.nme
import transform.LiftCoverage
import util.{SimpleIdentitySet, EqHashMap, SrcPos}
import printing.Formatting.Shown
import tpd.*
import reflect.ClassTag
import reporting.{trace, StoreReporter}
import Capabilities.*

/** The separation checker is  a tree traverser that is run after capture checking.
 *  It checks tree nodes for various separation conditions, explained in the
 *  methods below. Rough summary:
 *
 *   - Hidden sets of arguments must not be referred to in the same application
 *   - Hidden sets of (result-) types must not be referred to later in the same scope.
 *   - Returned hidden sets can only refer to consume parameters.
 *   - If returned hidden sets refer to an enclosing this, the reference must be
 *     from a consume method.
 *   - Consumed entities cannot be used subsequently.
 *   - Entities cannot be consumed in a loop, unless they are created afresh
 *     in each iteration and not stored where a later iteration can reach them.
 *   - A local mutable variable whose value was consumed cannot be used until it
 *     is assigned a new value, also in later iterations of an enclosing loop.
 */
object SepCheck:

  /** Consumed local mutable variables, with the position and role in which each was consumed */
  type ConsumedVars = Map[Symbol, (SrcPos, TypeRole)]

  /** The capabilities held by the value of a local mutable variable. Each is
   *  mapped to the assignment or definition that stored it in the variable.
   */
  type VarContents = Map[Capability, Tree]

  /** Where a capability consumed as what a variable holds comes from: the
   *  assignment or definition that stored it in the variable, and the variable
   */
  type ContentOrigin = (Tree, Symbol)

  /** The flow-sensitive state of local mutable variables at a point in the code.
   *  @param consumed    the variables whose current value has been consumed
   *  @param contents    the exclusive capabilities each variable's value may hold.
   *                     Consuming the variable consumes them.
   *  @param aliases     vals that hold the current value of a variable, mapped to
   *                     the variable: synthetic vals such as the temporaries of
   *                     lifted named arguments, and pattern binders
   *  @param unassigned  the variables that may not have been assigned since
   *                     the start of the loop iteration being explored
   *  The empty state is the state of code that is not reached, such as the code
   *  after a return.
   */
  case class VarState(
      consumed: ConsumedVars,
      contents: Map[Symbol, VarContents],
      aliases: Map[Symbol, Symbol],
      unassigned: Set[Symbol]):

    /** The state at a point reached from either `this` or `that` */
    def join(that: VarState): VarState =
      VarState(
        consumed ++ that.consumed,
        that.contents.foldLeft(contents): (acc, entry) =>
          val (v, cs) = entry
          acc.updated(v, acc.getOrElse(v, Map.empty) ++ cs),
        aliases ++ that.aliases,
        unassigned ++ that.unassigned)

    /** The state after the variables `vs` are assigned values that hold nothing.
     *  Their consumptions and contents are gone, and so are their aliases.
     */
    def without(vs: Set[Symbol]): VarState =
      VarState(
        consumed -- vs,
        contents -- vs,
        aliases.filter((alias, v) => !vs.contains(alias) && !vs.contains(v)),
        unassigned -- vs)

    /** The state after `v` is assigned a value that holds `content` */
    def assign(v: Symbol, content: VarContents): VarState =
      VarState(
        consumed - v,
        if content.isEmpty then contents - v else contents.updated(v, content),
        aliases.filter((_, aliased) => aliased != v),
        unassigned - v)

  object VarState:
    val empty = VarState(Map.empty, Map.empty, Map.empty, Set.empty)

  /** The effect of one iteration of a loop on the state of variables, as seen
   *  by an exploratory pass that starts with no variable consumed and all
   *  variables in `vars` unassigned. Assignments and joins are the only
   *  operations on the state, so an iteration that starts in state `s` ends in
   *  `s` without the variables assigned on every path, joined with the state the
   *  exploratory pass ends in.
   *  @param vars             the variables referred to in the loop
   *  @param afterCond        the state after the condition
   *  @param atEnd            the state at the end of the iteration
   *  @param consumedAtStart  the variables the iteration may consume while they
   *                          still hold their value from the start of the iteration
   *  @param everVars         the variables the iteration consumes anywhere, and
   *                          all contents and aliases they have in it
   */
  case class LoopSummary(
      vars: Set[Symbol], afterCond: VarState, atEnd: VarState,
      consumedAtStart: ConsumedVars, everVars: VarState):

    /** The state in which iterations start if the loop is entered in `before`.
     *  Each iteration starts in the state the previous one ended in, and the
     *  join of `before` with what one iteration adds is a fixpoint.
     */
    def iterationStart(before: VarState): VarState =
      before.join(atEnd.copy(unassigned = Set.empty))

    /** The state after the loop, which is left right after its condition */
    def afterLoop(start: VarState): VarState =
      val assigned = vars -- afterCond.unassigned
      start.without(assigned).join(afterCond.copy(unassigned = Set.empty))

  /** Enumerates kinds of captures encountered so far */
  enum Captures derives CanEqual:
    case None
    case Explicit   // one or more explicitly declared captures
    case Hidden     // exactly one hidden capture
    case NeedsCheck // one hidden capture and one other capture (hidden or declared)

    def add(that: Captures): Captures =
      if this == None then that
      else if that == None then this
      else if this == Explicit && that == Explicit then Explicit
      else NeedsCheck
  end Captures

  /** The role in which a checked type appears, used for composing error messages */
  enum TypeRole derives CanEqual:
    case Result(sym: Symbol, inferred: Boolean)
    case Argument(arg: Tree, meth: Symbol)
    case Qualifier(qual: Tree, meth: Symbol)
    case RHS(rhs: Tree, mvar: Symbol)

    /** If this is a Result role, the associated symbol, otherwise NoSymbol */
    def dclSym = this match
      case Result(sym, _) => sym
      case _ => NoSymbol

    /** A textual description of this role */
    def description(using Context): String = this match
      case Result(sym, inferred) =>
        def inferredStr = if inferred then " inferred" else ""
        def resultStr = if sym.info.isInstanceOf[MethodicType] then " result" else ""
        i"${sym.sanitizedDescription}'s$inferredStr$resultStr type"
      case TypeRole.Argument(_, _) =>
        "the argument's adapted type"
      case TypeRole.Qualifier(_, meth) =>
        i"the type of the prefix to a call of ${meth.sanitizedDescription}"
      case RHS(rhs, lhsSym) =>
        i"the type of the value assigned to $lhsSym"

    /** A description how a reference was consumed in this role */
    def howConsumed(using Context): String = this match
      case TypeRole.Result(meth, _) => i"returned in the result of ${meth.sanitizedDescription}"
      case TypeRole.Argument(_, meth) => i"passed as a consume parameter to ${meth.sanitizedDescription}"
      case TypeRole.Qualifier(_, meth) => i"used as a prefix to consume ${meth.sanitizedDescription}"
      case TypeRole.RHS(_, mvar) => i"consumed in an assignment to $mvar"
  end TypeRole

  /** A class for segmented sets of consumed references.
   *  References are associated with the source positions where they first appeared.
   *  References are compared with `eq`.
   */
  abstract class ConsumedSet:
    /** The references in the set. The array should be treated as immutable in client code */
    def refs: Array[Capability]

    /** The associated source positions and type roles. The array should be treated as immutable in client code */
    def locs: Array[(SrcPos, TypeRole)]

    /** For references consumed as what a local mutable variable holds, the
     *  assignment or definition that stored them there and the variable, otherwise
     *  null. The array should be treated as immutable in client code.
     */
    def origins: Array[ContentOrigin | Null]

    /** The number of references in the set */
    def size: Int

    def toMap: Map[Capability, (SrcPos, TypeRole)] = refs.take(size).zip(locs).toMap

    def show(using Context) =
      s"[${toMap.map((ref, loc) => i"$ref -> $loc").toList}]"
  end ConsumedSet

  /** A fixed consumed set consisting of the given references `refs` and
   *  associated source positions `locs` and origins `origins`
   */
  class ConstConsumedSet(
      val refs: Array[Capability], val locs: Array[(SrcPos, TypeRole)],
      val origins: Array[ContentOrigin | Null]) extends ConsumedSet:
    def size = refs.size

  /** A mutable consumed set, which is initially empty */
  class MutConsumedSet extends ConsumedSet:
    var refs: Array[Capability] = new Array(4)
    var locs: Array[(SrcPos, TypeRole)] = new Array(4)
    var origins: Array[ContentOrigin | Null] = new Array(4)
    var size = 0
    var directPeaks : Refs = emptyRefs

    private def double[T <: AnyRef : ClassTag](xs: Array[T]): Array[T] =
      Array.copyOf(xs, xs.length * 2)

    private def ensureCapacity(added: Int): Unit =
      if size + added > refs.length then
        refs = double(refs)
        locs = double(locs)
        origins = Array.copyOf(origins, origins.length * 2)

    /** If `ref` is in the set, its associated source position, otherwise `null` */
    def get(ref: Capability): (SrcPos, TypeRole) | Null =
      var i = 0
      while i < size && (refs(i) ne ref) do i += 1
      if i < size then locs(i) else null

    def clashing(ref: Capability)(using Context): (SrcPos, TypeRole) | Null =
      val refPeaks = ref.directPeaks
      if !directPeaks.sharedPeaks(refPeaks).isEmpty then
        var i = 0
        while i < size && refs(i).directPeaks.sharedPeaks(refPeaks).isEmpty do
          i += 1
        assert(i < size)
        locs(i)
      else null

    /** If `ref` is not yet in the set, add it with given source position and
     *  origin. Only the first position and origin of a reference are kept.
     */
    def put(ref: Capability, loc: (SrcPos, TypeRole), origin: ContentOrigin | Null = null)(using Context): Unit =
      if get(ref) == null then
        ensureCapacity(1)
        refs(size) = ref
        locs(size) = loc
        origins(size) = origin
        size += 1
        directPeaks  = directPeaks  ++ ref.directPeaks

    /** Add all references with their associated positions from `that` which
     *  are not yet in the set.
     */
    def ++= (that: ConsumedSet)(using Context): Unit =
      for i <- 0 until that.size do put(that.refs(i), that.locs(i), that.origins(i))

    /** Run `op` and return any new references it created in a separate `ConsumedSet`.
     *  The current mutable set is reset to its state before `op` was run.
     */
    def segment(op: => Unit): ConsumedSet =
      val start = size
      val savedPeaks = directPeaks
      try
        op
        if size == start then EmptyConsumedSet
        else ConstConsumedSet(refs.slice(start, size), locs.slice(start, size), origins.slice(start, size))
      finally
        size = start
        directPeaks  = savedPeaks
  end MutConsumedSet

  val EmptyConsumedSet = ConstConsumedSet(Array(), Array(), Array())

  case class PeaksPair(actual: Refs, hidden: Refs)

  case class DefInfo(tree: ValOrDefDef, symbol: Symbol, hidden: Refs, hiddenPeaks: Refs)

  extension (refs: Refs)

    private def peaks(using Context): Refs =
      refs.filter(_.isTerminalCapability)

    private def nonPeaks(using Context): Refs =
      refs.filter(!_.isTerminalCapability)

    /** The footprint of a set of capabilities `refs` is the closure
     *  of `refs` under `_.captureSetOfInfo`, dropping any shared terminal
     *  capabilities. If `followHidden` is true, we close under both
     *  `_.captureSetOfInfo` and `_.hiddenElems`.
     */
    private def computeFootprint(followHidden: Boolean)(using Context): Refs =
      def recur(seen: Refs, acc: Refs, newElems: List[Capability]): Refs = trace(i"peaks $acc, $newElems = "):
        newElems match
        case newElem :: newElems1 =>
          if seen.contains(newElem) then
            recur(seen, acc, newElems1)
          else newElem.stripRestricted.stripExcluded.stripReadOnly match
            case _: LocalCap if !newElem.isKnownClassifiedAs(defn.Caps_SharedCapability) =>
              val hiddens = if followHidden then newElem.hiddenSet.toList else Nil
              recur(seen + newElem, acc + newElem, hiddens ++ newElems1)
            case _ if newElem.isTerminalCapability =>
              recur(seen + newElem, acc, newElems1)
            case _ =>
              recur(seen + newElem, acc + newElem, newElem.captureSetOfInfo.dropEmpties().elems.toList ++ newElems1)
        case Nil => acc
      recur(emptyRefs, emptyRefs, refs.toList)

    /** The direct footprint of a set of capabilities `refs` is the closure
     *  of `refs` under `_.captureSetOfInfo`, dropping any shared terminal
     *  capabilities.
     */
    private def directFootprint(using Context): Refs =
      computeFootprint(followHidden = false)

    /** The complete footprint of a set of capabilities `refs` is the closure
     *  of `refs` under `_.captureSetOfInfo` and `_.hiddenElems`, dropping any shared terminal
     *  capabilities.
     */
    private def completeFootprint(using Context): Refs =
      computeFootprint(followHidden = true)

    /** Same as completeFootprint.peaks under new scheme. Was maximal elements before */
    private def allPeaks(using Context): Refs =
      completeFootprint.peaks

    /** The shared elements between the peak sets `refs` and `other`.
     *  These are the core capabilities `r` such that `r` appears (possibly
     *  classified or readOnly) in one set, the other set contains a capability
     *  `s` (possibly classified or readOnly) where `s` covers `r`, and at least
     *  one of the two is not readOnly. Two readOnly capabilities never conflict,
     *  but a writer of `s` conflicts with a reader of anything inside `s`, and
     *  a reader of `s` conflicts with a writer of anything inside `s`.
     *  @see overlapWith, covers in Capability
     */
    private def sharedPeaks(other: Refs)(using Context): Refs =
      def common(refs1: Refs, refs2: Refs) =
        var acc: Refs = emptyRefs
        refs1.foreach: ref =>
          val coreRef = ref.core
          val isCovered = refs2.exists: ref2 =>
            !(ref.isReadOnly && ref2.isReadOnly)
            && ref2.core.coversLocalCap(coreRef)
          if isCovered then acc += coreRef
        acc
      assert(refs.forall(_.isTerminalCapability))
      assert(other.forall(_.isTerminalCapability))
      common(refs, other) ++ common(other, refs)

    /** The overlap of two footprint sets F1 and F2. This contains all exclusive references `r`
     *  such that one of the following is true:
     *   1.
     *      - one of the sets contains `r`
     *      - the other contains a capability `s` or `s.rd` where `s` covers `r`
     *   2.
     *      - one of the sets contains `r.rd`
     *      - the other contains a capability `s` where `s` covers `r`
     *
     *  @see covers in Capability
     */
    private def overlapWith(other: Refs)(using Context): Refs =
      val refs1 = refs
      val refs2 = other

      /** Exclusive capabilities in refs1 that are covered by exclusive or
       *  stripped read-only capabilties in refs2
       *  + stripped read-only capabilities in refs1 that are covered by an
       *    exclusive capability in refs2.
       */
      def common(refs1: Refs, refs2: Refs) =
        refs1.filter: ref =>
          ref.isExclusive() && refs2.exists(_.stripReadOnly.covers(ref))
        ++
        refs1
          .filter:
            case ReadOnly(ref @ TermRef(prefix: CoreCapability, _)) =>
              // We can get away testing only references with at least one field selection
              // here since stripped readOnly references that equal a reference in refs2
              // are added by the first clause of the symmetric call to common.
              refs2.exists(_.covers(prefix))
            case _ =>
              false
          .map(_.stripReadOnly)

      common(refs, other) ++ common(other, refs)
    end overlapWith

   /** Reduce a non-empty footprint set to
     *   1. all its non-terminial capabilities if that set is nonempty, or
     *   2. all its non-hidden capabilities if that set is nonempty, or
     *   3. the set itself if it consists only of hidden terminal capabilities.
     */
    def reduced(using Context): Refs =
      val concrete = refs.nonPeaks
      if !concrete.isEmpty then concrete
      else
        val notHidden = refs -- refs.flatMap(_.hiddenSet)
        if !notHidden.isEmpty then notHidden
        else refs

    /** The non-terminal elements hidden directly or indirectly by a terminal
     *  capability in `refs`. E g. if `R = {x, <any hiding <y, <any hiding z>>}` then
     *  its hidden set is `{y, z}`.
     */
    private def transHiddenSet(using Context): Refs =
      val seen: util.EqHashSet[Capability] = new util.EqHashSet

      def recur(refs: Refs): Refs =
        (emptyRefs /: refs): (elems, elem) =>
          if seen.add(elem)
          then elems ++ elem.computeHiddenSet(refs => refs ++ recur(refs))
          else elems

      recur(refs)
    end transHiddenSet

    /** Subtract all elements that are covered by some element in `others` from this set. */
    private def deduct(others: Refs)(using Context): Refs =
      refs.filter: ref =>
        !others.exists(_.covers(ref))

    /** Deduct `sym` and `sym*` from `refs` */
    private def deductSymRefs(sym: Symbol)(using Context): Refs =
      val ref = sym.termRef
      if ref.isTrackableRef then refs - ref
      else refs

  end extension

  extension (ref: Capability)
    def directPeaks (using Context): Refs =
      SimpleIdentitySet(ref).directFootprint.peaks

class SepCheck(checker: CheckCaptures.CheckerAPI) extends tpd.TreeTraverser:
  import checker.*
  import SepCheck.*

  /** The set of capabilities that are hidden by a polymorphic result type
   *  of some previous definition.
   */
  private var defsShadow: Refs = emptyRefs

  /** The previous val or def definitions encountered during separation checking
   *  in reverse order. These all enclose and precede the current traversal node.
   */
  private var previousDefs: List[DefInfo] = Nil

  /** The set of references that were consumed so far in the current method */
  private var consumed: MutConsumedSet = MutConsumedSet()

  /** Infos about Labeled expressions enclosing the current traversal point.
   *  For each labeled expression, its label name, and a list buffer containing,
   *  for each return expression referring to that label, its consumed set and
   *  the state of `varState` at the return.
   */
  private var openLabeled: List[(Name, mutable.ListBuffer[(ConsumedSet, VarState)])] = Nil

  /** The state of local mutable variables at the current traversal point. Unlike
   *  `consumed`, it is flow-sensitive: assigning to a variable makes it available
   *  again.
   */
  private var varState: VarState = VarState.empty

  /** What happened to variables so far in the innermost enclosing `try` block,
   *  method, class, lazy val, by-name argument, or exploratory pass: the variables
   *  consumed, including those that were assigned again afterwards, and all
   *  contents and aliases they had.
   */
  private var everVars: VarState = VarState.empty

  /** Add the consumptions, contents and aliases of `state` to `everVars` */
  private def remember(state: VarState): Unit =
    everVars = everVars.join(state.copy(unassigned = Set.empty))

  /** The mirror capabilities of local mutable variables, mapped back to the variables */
  private val mirroredVars = util.EqHashMap[Symbol, Symbol]()

  /** For each loop and the aliases before it, the effect of one iteration on
   *  the state of variables, as computed by an exploratory pass.
   */
  private val loopSummaries = mutable.HashMap[(Tree, Map[Symbol, Symbol]), LoopSummary]()

  /** During an exploratory pass, the variables consumed while they may still
   *  hold the value they had at the start of the iteration, with the position
   *  and role of their first consumption.
   */
  private var consumedAtStart: mutable.Map[Symbol, (SrcPos, TypeRole)] | Null = null

  /** Are we in an exploratory pass, which only computes the effect of a loop
   *  iteration on variables? Its errors are discarded.
   */
  private def exploring = consumedAtStart != null

  /** In an exploratory pass, record that `v` is consumed at `loc` if it may still
   *  hold its value from the start of the iteration and was not consumed before
   */
  private def noteConsumedAtStart(v: Symbol, loc: (SrcPos, TypeRole)): Unit =
    if exploring && varState.unassigned.contains(v) && !consumedAtStart.nn.contains(v) then
      consumedAtStart.nn(v) = loc

  /** The deep capture set of an argument or prefix widened to the formal parameter, if
   *  the latter contains an `any`.
   */
  private def formalCaptures(arg: Tree)(using Context): Refs =
    arg.formalType.orElse(arg.nuType).spanCaptureSet.elems

   /** The span capture set of the type of `tree`. */
  private def spanCaptures(tree: Tree)(using Context): Refs = tree.nuType.widen match
    case _: MethodOrPoly if tree.symbol.is(Method) => tree.symbol.useSet.elems
    case _ => tree.nuType.spanCaptureSet.elems

  /** The capability of local mutable variable `v`, which every read and write of
   *  `v` uses. It is the mirror created during capture checking, or null if
   *  `v` is not tracked. (`isLocalMutable` cannot be used here since language
   *  imports are not in scope during separation checking.)
   */
  private def varCapability(v: Symbol)(using Context): TermRef | Null =
    ccState.varMirrors.lookup(v) match
      case null => null
      case mirror: Symbol => mirror.termRef

  /** The tracked local mutable variable whose value is `tree`, or NoSymbol.
   *  Passing this value to a consume parameter consumes the variable.
   */
  private def consumableVar(tree: Tree)(using Context): Symbol = tree match
    case tree: Ident if tree.symbol.isMutableVar && varCapability(tree.symbol) != null =>
      tree.symbol
    case tree: Ident =>
      varState.aliases.getOrElse(tree.symbol, NoSymbol)
    case Select(qual, _) if !tree.symbol.isRealMethod =>
      // Consuming a field of the variable's value consumes the whole value
      consumableVar(qual)
    case Typed(expr, _) => consumableVar(expr)
    case Block(_, expr) => consumableVar(expr)
    case Inlined(_, _, expr) => consumableVar(expr)
    case TypeApply(Select(qual, _), _) if isPatmatCast(tree) => consumableVar(qual)
    case _ => NoSymbol

  /** The exclusive capabilities that `rhs` stores in a variable, mapped to the
   *  assignment or definition `origin` that stores them. If `rhs` is the value
   *  of another variable, these include what that variable holds.
   */
  private def contentsOf(rhs: Tree, origin: Tree)(using Context): VarContents =
    val fromVar = consumableVar(rhs) match
      case NoSymbol => Map.empty
      case w => varState.contents.getOrElse(w, Map.empty)
    val direct = spanCaptures(rhs).directFootprint.nonPeaks.toList.filter: ref =>
      !ref.stripReadOnly.isKnownClassifiedAs(defn.Caps_SharedCapability) && !mirroredVar(ref).exists
    fromVar ++ direct.map(_ -> origin)

  /** Assign the value of `rhs` to the variable or field `v` in `origin`. If the
   *  type of `v` hides its value and `rhs` is the value of a different variable,
   *  the value moves out of that variable, which consumes it.
   */
  private def assignVar(v: Symbol, rhs: Tree, origin: Tree)(using Context): Unit =
    // Only a type with a root capability, such as `Slice^`, hides what is stored.
    // Otherwise the type of `v` tracks the capabilities of its value.
    val hides = v.info.spanCaptureSet.elems.exists(_.isTerminalCapability)
    val content = if hides then contentsOf(rhs, origin) else Map.empty
    val w = consumableVar(rhs)
    if hides && w.exists && w != v then consumeVar(w, rhs, rhs.srcPos, TypeRole.RHS(rhs, v))
    if varCapability(v) != null then
      varState = varState.assign(v, content)
      remember(VarState.empty.copy(contents = Map(v -> content)))

  /** Record that the value of variable `v`, passed as `arg`, is consumed at `pos`
   *  in `role`. Nothing is recorded if the value has no exclusive capabilities.
   *  Otherwise the capabilities the value holds are consumed as well.
   *  The value cannot be consumed by code that may run later or more than once,
   *  such as the body of a closure, a local method, or a lazy val.
   */
  private def consumeVar(v: Symbol, arg: Tree, pos: SrcPos, role: TypeRole)(using Context): Unit =
    val consumesExclusive = spanCaptures(arg).directFootprint.exists: ref =>
      !ref.stripReadOnly.isKnownClassifiedAs(defn.Caps_SharedCapability)
    if consumesExclusive then
      val isDeferred =
        ctx.owner.ownersIterator.takeWhile(_ != v.owner).exists: owner =>
          owner.is(Method) || owner.isClass || owner.is(Lazy)
        || byNameArgs.exists(arg => !arg.span.contains(v.span))
      if isDeferred then
        report.error(
          em"""Separation failure: non-local $v cannot be ${role.howConsumed}
              |in code that may run later or more than once, such as a closure,
              |a method, a lazy val, or a by-name argument. A while loop can consume
              |it in each iteration if the iteration assigns it again.""",
          pos)
      else
        // Illegal contents, such as a parameter that is not a consume parameter,
        // were already reported where they were stored in the variable.
        for (ref, origin) <- varState.contents.getOrElse(v, Map.empty) do
          consumed.put(ref, (pos, role), (origin, v))
        noteConsumedAtStart(v, (pos, role))
        varState = varState.copy(consumed = varState.consumed.updated(v, (pos, role)))
        remember(VarState.empty.copy(consumed = Map(v -> (pos, role))))

   /** The deep capture set of the type of `tree` */
  private def deepCaptures(tree: Tree)(using Context): Refs =
   tree.nuType.deepCaptureSet.elems

  // ---- Error reporting TODO Once these are stabilized, move to messages -----" +

  def synthNote(tree: Tree)(using Context): String =
    if tree.span.isZeroExtent then
      def synthText =
        if tree.isInstanceOf[DefTree]
        then i"definition of ${tree.symbol} in:  $tree"
        else i"tree:  $tree"
      i"\n\nThe error occurred for a synthesized $synthText"
    else ""

  def overlapStr(hiddenSet: Refs, clashSet: Refs)(using Context): String =
    val hiddenFootprint = hiddenSet.directFootprint
    val clashFootprint = clashSet.directFootprint
    val shared = hiddenFootprint.overlapWith(clashFootprint).reduced
    if shared.isEmpty then i"${CaptureSet(shared)}"
    else shared.nth(0) match
      case localCap: LocalCap =>
        if ctx.settings.YccVerbose.value then i"{$localCap}"
        else i"{`$localCap` of ${localCap.ccOwnerStr}}"
      case _ =>
        i"${CaptureSet(shared)}"

  /** Report a separation failure in an application `fn(args)`
   *  @param fn          the function
   *  @param parts       the function prefix followed by the flattened argument list
   *  @param polyArg     the clashing argument to a polymorphic formal
   *  @param clashing    the argument, function prefix, or entire function application result with
   *                     which it clashes,
   *
   */
  def sepApplyError(fn: Tree, parts: List[Tree], polyArg: Tree, clashing: Tree)(using Context): Unit =
    val polyArgIdx = parts.indexOf(polyArg).ensuring(_ >= 0) - 1
    val clashIdx = parts.indexOf(clashing) // -1 means entire function application
    def paramName(mt: Type, idx: Int): Option[Name] = mt match
      case mt @ MethodType(pnames) =>
        if idx < pnames.length then Some(pnames(idx)) else paramName(mt.resType, idx - pnames.length)
      case mt: PolyType => paramName(mt.resType, idx)
      case _ => None
    def formalName = paramName(fn.nuType.widen, polyArgIdx) match
      case Some(pname) => i"$pname "
      case _ => ""
    def qualifier = methPart(fn) match
      case Select(qual, _) => qual
      case _ => EmptyTree
    def isShowableMethod = fn.symbol.exists && !defn.isFunctionSymbol(fn.symbol.maybeOwner)
    def funType =
      if fn.symbol.exists && !qualifier.isEmpty then qualifier.nuType else fn.nuType
    def funStr =
      if isShowableMethod then i"${fn.symbol}: ${fn.symbol.info}"
      else i"a function of type ${funType.widen}"
    def clashArgStr = clashIdx match
      case -1 => "function result"
      case 0  => "function prefix"
      case 1  => "first argument "
      case 2  => "second argument"
      case 3  => "third argument "
      case n  => s"${n}th argument  "
    def clashTypeStr =
      if clashIdx == 0 && !isShowableMethod then "" // we already mentioned the type in `funStr`
      else i" with type  ${clashing.nuType}"
    val hiddenSet = formalCaptures(polyArg).transHiddenSet
    val clashSet = if clashIdx == -1 then deepCaptures(clashing) else spanCaptures(clashing)
    val hiddenFootprint = hiddenSet.completeFootprint
    val clashFootprint = clashSet.completeFootprint

    report.error(
      em"""Separation failure: argument of type  ${polyArg.nuType}
          |to $funStr
          |corresponds to capture-polymorphic formal parameter ${formalName}of type  ${polyArg.formalType}
          |and hides capabilities  ${CaptureSet(hiddenSet)}.
          |Some of these overlap with the captures of the ${clashArgStr.trim}$clashTypeStr.
          |
          |  Hidden set of current argument        : ${CaptureSet(hiddenSet)}
          |  Hidden footprint of current argument  : ${CaptureSet(hiddenFootprint.nonPeaks)}
          |  Capture set of $clashArgStr        : ${CaptureSet(clashSet)}
          |  Footprint set of $clashArgStr      : ${CaptureSet(clashFootprint.nonPeaks)}
          |  The two sets overlap at               : ${overlapStr(hiddenFootprint, clashFootprint)}""",
      polyArg.srcPos)

  /** Report a use/definition failure, where a previously hidden capability is
   *  used again.
   *  @param tree        the tree where the capability is used
   *  @param clashing    the tree where the capability is previously hidden,
   *                     or emptyTree if none exists
   *  @param used        the uses of `tree`
   *  @param hidden      the hidden set of the clashing def,
   *                     or the global hidden set if no clashing def exists
   */
  def sepUseError(tree: Tree, clashingDef: ValOrDefDef | Null, used: Refs, hidden: Refs)(using Context): Unit =
    if clashingDef != null then
      def resultStr = if clashingDef.isInstanceOf[DefDef] then " result" else ""
      //println(i"sep use error: previous ${clashingDef.tpt.nuType}, ref = $used")
      report.error(
        em"""Separation failure: Illegal access to ${overlapStr(hidden, used)} which is hidden by the previous definition
            |of ${clashingDef.symbol} with$resultStr type ${clashingDef.tpt.nuType}.
            |This type hides capabilities  ${CaptureSet(hidden)}${synthNote(tree)}""",
        tree.srcPos)
    else
      report.error(
        em"""Separation failure: illegal access to ${overlapStr(hidden, used)} which is hidden by some previous definitions
            |No clashing definitions were found. This might point to an internal error.""",
        tree.srcPos)

  /** If `ref` is the capability of a local mutable variable, that variable */
  private def mirroredVar(ref: Capability)(using Context): Symbol = ref.stripReadOnly match
    case ref: TermRef if ref.symbol.info.typeSymbol == defn.Caps_Var =>
      if !mirroredVars.contains(ref.symbol) && mirroredVars.size != ccState.varMirrors.size then
        for (v, mirror) <- ccState.varMirrors.iterator do mirroredVars(mirror) = v
      mirroredVars.lookup(ref.symbol) match
        case null => NoSymbol
        case v: Symbol => v
    case _ => NoSymbol

  /** A description of `ref` for error messages. Other capabilities are kept as they
   *  are, so that the message can explain the roots they mention.
   */
  private def refShown(ref: Capability)(using Context): Shown = mirroredVar(ref) match
    case NoSymbol => ref
    case mvar => i"variable ${mvar.name}"

  /** Report a failure where a previously consumed capability is used again,
   *  @param ref     the capability that is used after being consumed
   *  @param loc     the position where the capability was consumed
   *  @param pos     the position where the capability was used again
   */
  def consumeError(ref: Capability, loc: (SrcPos, TypeRole), pos: SrcPos, reassignable: Boolean = false)(using Context): Unit =
    val (locPos, role) = loc
    val addendum =
      if reassignable then "\nIt can be used again after it is assigned a new value." else ""
    // A use before the consumption is reached from an earlier iteration of a loop
    val inEarlierIteration =
      if locPos.span.exists && pos.span.exists && locPos.span.start >= pos.span.start
      then " in an earlier iteration"
      else ""
    report.error(
      em"""Separation failure: Illegal access to ${refShown(ref)}, which was ${role.howConsumed}
          |on line ${locPos.line + 1}$inEarlierIteration and therefore is no longer available.$addendum""",
      pos)

  /** The symbols defined in `tree`, including the binders of patterns */
  private def definedIn(tree: Tree)(using Context): Set[Symbol] =
    tree.deepFold(Set.empty[Symbol]): (syms, t) =>
      t match
        case t: (ValOrDefDef | Bind) => syms + t.symbol
        case _ => syms

  /** The root of the path of `ref` if it is a term, or NoSymbol. The root of a
   *  local mutable variable's capability is the variable.
   */
  private def rootSymbol(ref: Capability)(using Context): Symbol = ref.pathRoot match
    case root: TermRef => mirroredVar(root).orElse(root.symbol)
    case _ => NoSymbol

  /** Is `ref` created afresh in each iteration of a loop that defines `locals`?
   *  This is the case if everything `ref` can reach, following both capture sets
   *  and hidden sets, is defined in the loop body.
   */
  private def isIterationLocal(ref: Capability, locals: Set[Symbol])(using Context): Boolean =
    iterationRoots(ref, locals) != null

  /** If `ref` is created afresh in each iteration of a loop that defines
   *  `locals`, the roots of the paths it can reach, otherwise null.
   */
  private def iterationRoots(ref: Capability, locals: Set[Symbol])(using Context): Set[Symbol] | Null =
    def isLocal(sym: Symbol) = locals.exists(sym.isContainedIn)
    val seen = util.EqHashSet[Capability]()
    val roots = mutable.Set[Symbol]()
    def hasLocalRoot(elem: Capability) =
      val root = rootSymbol(elem)
      roots += root
      root.exists && isLocal(root)
    def recur(elem: Capability): Boolean =
      if !seen.add(elem) || elem.isKnownClassifiedAs(defn.Caps_SharedCapability) then true
      else elem.stripRestricted.stripExcluded.stripReadOnly match
        case core: LocalCap =>
          // A local root of a path such as `x.s` stands for `x.s`, so it is local
          // only if `x` is. Its owner is the owner of `x`.
          val ownerIsLocal = core.prefix match
            case pre: Capability => recur(pre)
            case _ => isLocal(core.ccOwner)
          ownerIsLocal && core.hiddenSet.elems.forall(recur)
        case core if core.isTerminalCapability =>
          false
        case core =>
          hasLocalRoot(core) && core.captureSetOfInfo.elems.forall(recur)
    if recur(ref) then roots.toSet else null

  /** Report a failure where a capability is consumed in a loop.
   *  @param ref     the capability
   *  @param pos     the position where the capability was consumed
   */
  def consumeInLoopError(ref: Capability, loc: (SrcPos, TypeRole))(using Context): Unit =
    val (pos, role) = loc
    report.error(
      em"""Separation failure: ${refShown(ref)} appears in a loop, therefore it cannot
          |be ${role.howConsumed}.""",
      pos)

  // ------------ Checks -----------------------------------------------------

  /** Check separation between different arguments and between function
   *  prefix and arguments. A capability cannot be hidden by one of these arguments
   *  and also be either explicitly referenced or hidden by the prefix or another
   *  argument. "Hidden" means: the capability is in the deep capture set of the
   *  argument and appears in the hidden set of the corresponding (capture-polymorphic)
   *  formal parameter. Howeber, we do allow explicit references to a hidden
   *  capability in later arguments, if the corresponding formal parameter mentions
   *  the parameter where the capability was hidden. For instance in
   *
   *    def seq(x: () => Unit; y ->{any, x} Unit): Unit
   *    def f: () ->{io} Unit
   *
   *  we do allow `seq(f, f)` even though `{f, io}` is in the hidden set of the
   *  first parameter `x`, since the second parameter explicitly mentions `x` in
   *  its capture set.
   *
   *  Also check separation via checkType within individual arguments widened to their
   *  formal paramater types.
   *
   *  @param fn            the applied function
   *  @param args          the flattened argument lists
   *  @param app           the entire application tree
   *  @param deps          cross argument dependencies: maps argument trees to
   *                       those other arguments that where mentioned by coorresponding
   *                       formal parameters.
   *  @param resultPeaks   peaks in the result type that could interfere with the
   *                       hidden sets of formal parameters
   */
  private def checkApply(fn: Tree, args: List[Tree], app: Tree, deps: collection.Map[Tree, List[Tree]], resultPeaks: Refs)(using Context): Unit =
    val (qual, fnCaptures) = methPart(fn) match
      case Select(qual, _) => (qual, qual.nuType.captureSet)
      case fn1 if fn1.symbol.is(Method) => (fn1, fn1.symbol.useSet)
      case fn1 => (fn1, CaptureSet.empty)
    var currentPeaks = PeaksPair(fnCaptures.elems.allPeaks, emptyRefs)
    val partsWithPeaks = mutable.ListBuffer[(Tree, PeaksPair)]() += (qual -> currentPeaks)

    capt.println(
      i"""check separate $fn($args), fnCaptures = $fnCaptures,
         |  formalCaptures = ${args.map(arg => CaptureSet(formalCaptures(arg)))},
         |  actualCaptures = ${args.map(arg => CaptureSet(spanCaptures(arg)))},
         |  resultPeaks = ${resultPeaks},
         |  deps = ${deps.toList}""")
    val parts = qual :: args
    var reported: SimpleIdentitySet[Tree] = SimpleIdentitySet.empty

    for arg <- args do
      val argPeaks = PeaksPair(
          spanCaptures(arg).allPeaks,
          if arg.needsSepCheck then formalCaptures(arg).transHiddenSet.allPeaks else emptyRefs)
      val argDeps = deps(arg)

      def clashingPart(argPeaks: Refs, selector: PeaksPair => Refs): Tree =
        partsWithPeaks.find: (prev, prevPeaks) =>
          !argDeps.contains(prev)
          && !selector(prevPeaks).sharedPeaks(argPeaks).isEmpty
        match
          case Some(prev, _) => prev
          case None => EmptyTree

      // 1. test argPeaks.actual against previously captured hidden sets
      if !argPeaks.actual.sharedPeaks(currentPeaks.hidden).isEmpty then
        val clashing = clashingPart(argPeaks.actual, _.hidden)
        if !clashing.isEmpty then
          sepApplyError(fn, parts, clashing, arg)
          reported += clashing
        else assert(!argDeps.isEmpty)

      if arg.needsSepCheck then
        //println(i"testing $arg, formal = ${arg.formalType}, peaks = ${argPeaks.actual}/${argPeaks.hidden} against ${currentPeaks.actual}")
        checkType(arg.formalType, arg.srcPos, TypeRole.Argument(arg, fn.symbol))
        // 2. test argPeaks.hidden against previously captured actuals
        if !argPeaks.hidden.sharedPeaks(currentPeaks.actual).isEmpty then
          val clashing = clashingPart(argPeaks.hidden, _.actual)
          if !clashing.isEmpty then
            if !reported.contains(clashing) then
              //println(i"CLASH $arg / ${argPeaks.formal} vs $clashing / ${peaksOfTree(clashing).actual} / ${spanCaptures(clashing).peaks}")
              sepApplyError(fn, parts, arg, clashing)
          else assert(!argDeps.isEmpty)

      partsWithPeaks += (arg -> argPeaks)
      currentPeaks = PeaksPair(
          currentPeaks.actual ++ argPeaks.actual,
          currentPeaks.hidden ++ argPeaks.hidden)
    end for

    if !resultPeaks.isEmpty then
      lazy val partPeaks = partsWithPeaks.toMap
      for arg <- args do
        if arg.needsSepCheck && !partPeaks(arg).hidden.sharedPeaks(resultPeaks).isEmpty then
          sepApplyError(fn, parts, arg, app)
  end checkApply

  def checkAssign(tree: Assign)(using Context): Unit =
    val Assign(lhs, rhs) = tree
    lhs.nuType match
      case lhsType: ObjectCapability if lhsType.pathOwner.exists =>
        val lhsOwner = lhsType.pathOwner

        /** A reference escapes into an outer var if it would have produced a
         *  level error if it did not have an Unscoped, unprefixed LocalCap
         *  in some underlying capture set.
         */
        def escapes(ref: Capability): Boolean = ref.pathRoot match
          case ref @ LocalCap(NoPrefix)
          if ref.classifier.derivesFrom(defn.Caps_Unscoped) =>
            // we have an escaping reference if the LocalCap's adjusted owner
            // is properly contained inside the scope of the variable.
            ref.ccOwner.widenOwner(skipModules = false).isProperlyContainedIn(lhsOwner)
          case _ =>
            ref.visibility.isProperlyContainedIn(lhsOwner) // ref itself is not levelOK
            && !ref.isTerminalCapability                   // ... and ...
            && ref.captureSetOfInfo.elems.exists(escapes)  // some underlying capability escapes

        val escaping = spanCaptures(rhs).filter(escapes)
        capt.println(i"check assign $tree, $lhsOwner, escaping = $escaping, ${escaping.directFootprint.nonPeaks}")
        checkConsumedRefs(escaping.directFootprint.nonPeaks, rhs.nuType,
          TypeRole.RHS(rhs, lhs.symbol),
          s"the value assigned to ${lhs.symbol} refers to", tree.srcPos)
      case _ =>
  end checkAssign

  /** Is `tree` a coverage-lifted local temp or a reference to one?
   *  These aliases are identified through the attachment set by `LiftCoverage`,
   *  not by broad synthetic checks.
   */
  private def isCoverageLiftedTemp(tree: Tree)(using Context): Boolean = tree match
    case tree: ValDef => tree.symbol.exists && LiftCoverage.isCoverageLiftedTemp(tree.symbol)
    case tree: Ident => tree.symbol.exists && LiftCoverage.isCoverageLiftedTemp(tree.symbol)
    case _ => false

  private def isPatmatCast(tree: Tree)(using Context): Boolean = tree match
    case tree: TypeApply => tree.symbol == defn.Any_typeCast
    case _ => false

  /** 1. Check that the capabilities used at `tree` don't overlap with
   *     capabilities hidden by a previous definition.
   *  2. Also check that none of the used capabilities was consumed before.
   */
  def checkUse(tree: Tree)(using Context): Unit =
    val used = tree.markedFree.elems
    if !used.isEmpty && !isCoverageLiftedTemp(tree) && !isPatmatCast(tree) then
      capt.println(i"check use $tree: $used")
      val usedPeaks = used.allPeaks
      if !defsShadow.allPeaks.sharedPeaks(usedPeaks).isEmpty then
        // Drop all Selects unless they select from a `this`
        def pathRoot(tree: Tree): Tree = tree match
          case Select(This(_), _) => tree
          case Select(prefix, _) => pathRoot(prefix)
          case _ => tree

        val rootSym = pathRoot(tree).symbol

        def findClashing(prevDefs: List[DefInfo]): Option[DefInfo] = prevDefs match
          case prevDef :: prevDefs1 =>
            if prevDef.symbol == rootSym then Some(prevDef)
            else if !prevDef.hiddenPeaks.sharedPeaks(usedPeaks).isEmpty then Some(prevDef)
            else findClashing(prevDefs1)
          case Nil =>
            None

        findClashing(previousDefs) match
          case Some(clashing) =>
            //println(i"check use $tree, $used, $rootSym, ${clashing.symbol}")
            if clashing.symbol != rootSym then
              sepUseError(tree, clashing.tree, used, clashing.hidden)
          case None =>
            sepUseError(tree, null, used, defsShadow)
      end if

      for ref <- used do
        val loc = consumed.clashing(ref)
        if loc != null then
          // println(i"consumed so far ${consumed.refs.toList} with peaks ${consumed.directPeaks.toList}, used = $used, exposed = ${ref.directPeaks }")
          consumeError(ref, loc, tree.srcPos)

      if varState.consumed.nonEmpty then
        val footprint = used.directFootprint
        varState.consumed.find((v, _) => footprint.exists(_.core eq varCapability(v))) match
          case Some((v, loc)) => consumeError(varCapability(v).nn, loc, tree.srcPos, reassignable = true)
          case None =>
  end checkUse

  /** If `tp` denotes some version of a singleton capability `x.type` the set `{x}`
   *  otherwise the empty set.
   */
  def explicitRefs(tp: Type)(using Context): Refs = tp match
    case tp: (TermRef | ThisType) if tp.isTrackableRef => tp.singletonCaptureSet.elems
    case AnnotatedType(parent, _) => explicitRefs(parent)
    case AndType(tp1, tp2) => explicitRefs(tp1) ++ explicitRefs(tp2)
    case OrType(tp1, tp2) => explicitRefs(tp1) ** explicitRefs(tp2)
    case _ => emptyRefs

  /** Check validity of consumed references `refsToCheck`. The references are consumed
   *  because they are hidden in a LocalCap result type or they are referred
   *  to in an argument to a consume parameter or in a prefix of a consume method --
   *  which one applies is determined by the role parameter.
   *
   *  This entails the following checks:
   *   - The reference must be defined in the same method or class as
   *     the access.
   *   - If the reference is to a term parameter, that parameter must be
   *     marked as consume as well.
   *   - If the reference is to a this type of the enclosing class, the
   *     access must be in a consume method.
   *
   *  References that extend caps.Sharable are excluded from checking.
   *  As a side effect, add all checked references with the given position `pos`
   *  to the global `consumed` map.
   *
   *  @param refsToCheck   the references to check
   *  @param tpe           the type containing those references
   *  @param role          the role in which the type apears
   *  @param descr         a textual description of the type and its relationship with the checked reference
   *  @param pos           position for error reporting
   */
  def checkConsumedRefs(refsToCheck: Refs, tpe: Type, role: TypeRole, descr: => String, pos: SrcPos)(using Context) = {
    val badParams = mutable.ListBuffer[Symbol]()
    def currentOwner = role.dclSym.orElse(ctx.owner)
    for hiddenRef <- refsToCheck do
      if !hiddenRef.stripReadOnly.isKnownClassifiedAs(defn.Caps_SharedCapability) then
        hiddenRef.pathRoot match
          case ref: TermRef if ref.symbol != role.dclSym =>
            val refSym = ref.symbol
            if currentOwner.enclosingMethodOrClassOrObject.isProperlyContainedIn(refSym.enclosingMethodOrClassOrObject) then
              report.error(em"""Separation failure: $descr non-local $refSym""", pos)
            else if refSym.is(TermParam)
              && !refSym.isConsume
              && currentOwner.isContainedIn(refSym.owner)
            then
              badParams += refSym
          case ref: ThisType =>
            def enclMethod(sym: Symbol): Symbol =
              val encl = sym.enclosingMethodOrClassOrObject
              if encl.isAnonymousFunction then enclMethod(encl.owner) else encl
            val encl = enclMethod(currentOwner)
            if !encl.is(Synthetic) && !encl.hasAnnotation(defn.ConsumeAnnot) then
              report.error(
                em"""Separation failure: $descr enclosing instance of class ${ref.cls}.
                    |The access must be in a consume method to allow this.""",
                pos)
          case _ =>

    if badParams.nonEmpty then
      def paramsStr(params: List[Symbol]): String = (params: @unchecked) match
        case p :: Nil => i"${p.name}"
        case p :: p2 :: Nil => i"${p.name} and ${p2.name}"
        case p :: ps => i"${p.name}, ${paramsStr(ps)}"
      val (pluralS, singleS) = if badParams.tail.isEmpty then ("", "s") else ("s", "")
      report.error(
        em"""Separation failure: $descr parameter$pluralS ${paramsStr(badParams.toList)}.
            |The parameter$pluralS need$singleS to be annotated with consume to allow this.""",
          pos)

    role match
      case _: TypeRole.Argument | _: TypeRole.Qualifier | _: TypeRole.RHS =>
        for ref <- refsToCheck do
          if !ref.stripReadOnly.isKnownClassifiedAs(defn.Caps_SharedCapability) then
            consumed.put(ref, (pos, role))
      case _ =>
  }

  /** Check separation conditions of type `tpe` that appears in `role`.
   *   1. Check that the parts of type `tpe` are mutually separated, as defined in
   *      `checkParts` below.
   *   2. Check that validity of all references consumed by the type as defined in
   *      `checkLegalRefs` below
   */
  def checkType(tpe: Type, pos: SrcPos, role: TypeRole)(using Context): Unit =

    /** Deduct some elements from `refs` according to the role of the checked type `tpe`:
     *   - If the the type apears as a (result-) type of a definition of `x`, deduct
     *       `x` and `x*`.
     *   - If the checked type (or, for arguments, the actual type of the argument)
     *     is morally a singleton type `y.type` deduct `y` and `y*` as well.
     */
    extension (refs: Refs) def pruned =
      val deductedType = role match
        case TypeRole.Argument(arg, _) => arg.tpe
        case _ => tpe
      refs.deductSymRefs(role.dclSym).deduct(explicitRefs(deductedType))

    def sepTypeError(parts: List[Type], genPart: Type, otherPart: Type): Unit =
      val captured = genPart.deepCaptureSet.elems
      val hiddenSet = captured.transHiddenSet.pruned
      val clashSet = otherPart.deepCaptureSet.elems
      var deepClashSet = clashSet.completeFootprint.nonPeaks.pruned
      if deepClashSet.isEmpty then
        deepClashSet = clashSet.completeFootprint.pruned
      report.error(
        em"""Separation failure in ${role.description} $tpe.
            |One part,  $genPart, hides capabilities  ${CaptureSet(hiddenSet)}.
            |Another part,  $otherPart,  captures capabilities  ${CaptureSet(deepClashSet)}.
            |The two sets overlap at  ${overlapStr(hiddenSet, deepClashSet)}.""",
        pos)

    /** Check that the parts of type `tpe` are mutually separated.
     *  This means that references hidden in some part of the type may not
     *  be explicitly referenced or hidden in some other part.
     */
    def checkParts(parts: List[Type]): Unit =
      var currentPeaks = PeaksPair(emptyRefs, emptyRefs)
      val partsWithPeaks = mutable.ListBuffer[(Type, PeaksPair)]()

      for part <- parts do
        val captured = part.deepCaptureSet.elems.pruned
        val hidden = captured.transHiddenSet.pruned
        val actual = captured ++ hidden
        val partPeaks = PeaksPair(actual.allPeaks, hidden.allPeaks)
        /*
        println(i"""check parts $parts
                   |current = ${currentPeaks.actual}/${currentPeaks.hidden}
                   |new = $captured/${captured.hiddenSet.pruned}
                   |new = ${captured.peaks}/${captured.hiddenSet.pruned.peaks}""")
        */

        def clashingPart(argPeaks: Refs, selector: PeaksPair => Refs): Type =
          partsWithPeaks.find: (prev, prevPeaks) =>
            !selector(prevPeaks).sharedPeaks(argPeaks).isEmpty
          match
            case Some(prev, _) => prev
            case None => NoType

        if !partPeaks.actual.sharedPeaks(currentPeaks.hidden).isEmpty then
          //println(i"CLASH ${partPeaks.actual} with ${currentPeaks.hidden}")
          val clashing = clashingPart(partPeaks.actual, _.hidden)
          //println(i"CLASH ${partPeaks.actual} with ${currentPeaks.hidden}")
          if clashing.exists then sepTypeError(parts, clashing, part)

        if !partPeaks.hidden.sharedPeaks(currentPeaks.actual).isEmpty then
          val clashing = clashingPart(partPeaks.hidden, _.actual)
          if clashing.exists then sepTypeError(parts, part, clashing)

        partsWithPeaks += (part -> partPeaks)
        currentPeaks = PeaksPair(
            currentPeaks.actual ++ partPeaks.actual,
            currentPeaks.hidden ++ partPeaks.hidden)
    end checkParts

    /** A traverser that collects part lists to check for separation conditions.
     *  The accumulator of type `Captures` indicates what kind of captures were
     *  encountered in previous parts.
     */
    object traverse extends TypeAccumulator[Captures]:

      /** A stack of part lists to check. We maintain this since immediately
       *  checking parts when traversing the type would check innermost to outermost.
       *  But we want to check outermost parts first since this prioritizes errors
       *  that are more obvious.
       */
      var toCheck: List[List[Type]] = Nil

      private val seen = mutable.Set.empty[Symbol]

      def apply(c: Captures, t: Type) =
        if variance < 0 then c
        else
          val t1 = t.dealias
          t1 match
            case t @ AppliedType(tycon, args) =>
              val c1 = foldOver(Captures.None, t)
              if c1 == Captures.NeedsCheck then
                toCheck = (tycon :: args) :: toCheck
              c.add(c1)
            case t @ CapturingType(parent, cs) =>
              val c1 = this(c, parent)
              if cs.elems.exists(_.core.isInstanceOf[LocalCap]) then c1.add(Captures.Hidden)
              else if !cs.elems.isEmpty then c1.add(Captures.Explicit)
              else c1
            case t: TypeRef if t.symbol.isAbstractOrParamType =>
              if seen.contains(t.symbol) then c
              else
                seen += t.symbol
                apply(apply(c, t.prefix), t.info.bounds.hi)
            case t =>
              foldOver(c, t)

    /** Check that no LocalCaps from the bounds of parameters or abstract types
     *  are hidden in the result. See issue #24539
     */
    def checkNoTParamBounds(refsToCheck: Refs, descr: => String, pos: SrcPos): Unit =
      for ref <- refsToCheck do
        ref match
          case ref: LocalCap =>
            ref.origin match
              case Origin.InDecl(sym, _) if sym.isAbstractOrParamType =>
                report.error(
                  em"""Separation failure: $descr $ref, which appears in the bound of $sym.
                      |This is not allowed. The $sym has to be returned explicitly in the result type.""",
                  pos)
              case _ =>
          case _ =>

    /** If `tpe` appears as a (result-) type of a definition, treat its
     *  hidden set of locally owned LocalCaps minus its explicitly declared footprint
     *  as consumed. If `tpe` appears as an argument to a consume parameter, treat
     *  its footprint as consumed.
     */
    def checkLegalRefs() = role match
      case TypeRole.Result(sym, _) =>
        if !sym.is(Case)  // We don't check so far binders in patterns since they
                          // have inferred universal types. TODO come back to this;
                          // either infer more precise types for such binders or
                          // "see through them" when we look at hidden sets.
        then
          var refs = tpe.deepCaptureSet.elems
          val refsCaps = refs.filter: elem =>
            elem.core match
              case core: LocalCap => core.ccOwner.isContainedIn(sym)
              case _ => false
          val refsStar = refsCaps.transHiddenSet
          val toCheck = refsStar.directFootprint.nonPeaks.deduct(refs.directFootprint.nonPeaks)
          def descr = i"${role.description} $tpe hides"
          checkConsumedRefs(toCheck, tpe, role, descr, pos)
          checkNoTParamBounds(refsStar, descr, pos)
      case TypeRole.Argument(arg, meth) =>
        if tpe.hasAnnotation(defn.ConsumeAnnot) then
          val capts = spanCaptures(arg).directFootprint.nonPeaks
          checkConsumedRefs(capts, tpe, role, i"argument to consume parameter with type ${arg.nuType} refers to", pos)
          val v = consumableVar(arg)
          // `freeze` returns its argument, so the variable keeps a frozen value
          if v.exists && meth != defn.Caps_freeze then consumeVar(v, arg, pos, role)
      case _ =>

    if !tpe.hasAnnotation(defn.UntrackedCapturesAnnot) then
      traverse(Captures.None, tpe)
      traverse.toCheck.foreach(checkParts)
      checkLegalRefs()
  end checkType

  /** Check the (result-) type of a definition of symbol `sym` */
  def checkType(tpt: Tree, sym: Symbol)(using Context): Unit =
    checkType(tpt.nuType, tpt.srcPos,
        TypeRole.Result(sym, inferred = tpt.isInstanceOf[InferredTypeTree]))

  /** The list of all individual method types making up some potentially
   *  curried method type.
   */
  private def collectMethodTypes(tp: Type): List[TermLambda] = tp match
    case tp: MethodType => tp :: collectMethodTypes(tp.resType)
    case tp: PolyType => collectMethodTypes(tp.resType)
    case _ => Nil

  /** The inter-parameter dependencies of the function reference `fn` applied
   *  to the argument lists `argss`. For instance, if `f` has type
   *
   *    f(x: A, y: B^{any, x}, z: C^{x, y}): D
   *
   *  then the dependencies of an application `f(a, b, c)` of type C^{y} is the map
   *
   *    [ b -> [a]
   *    , c -> [a, b] ]
   *
   * It also returns the interfering peaks of the result of the application. They are the
   * peaks of argument captures and deep captures of the result function type, minus the
   * those dependent on parameters. For instance,
   * if `f` has the type (x: A, y: B, c: C) -> (op: () ->{b} Unit) -> List[() ->{x, y, a} Unit], its interfering
   * peaks will be the peaks of `a` and `b`.
   */
  private def dependencies(fn: Tree, argss: List[List[Tree]], app: Tree)(using Context): (collection.Map[Tree, List[Tree]], Refs) =
    def isFunApply(sym: Symbol) =
      sym.name == nme.apply && defn.isFunctionClass(sym.owner)
    val mtpe =
      if fn.symbol.exists && !isFunApply(fn.symbol) then fn.symbol.info
      else fn.nuType.widen
    val mtps = collectMethodTypes(mtpe)
    assert(mtps.hasSameLengthAs(argss), i"diff for $fn: ${fn.symbol} /// $mtps /// $argss")
    val mtpsWithArgs = mtps.zip(argss)
    val argMap = mtpsWithArgs.toMap
    val deps = mutable.LinkedHashMap[Tree, List[Tree]]().withDefaultValue(Nil)

    def argOfDep(dep: Capability): Option[Tree] = dep match
      case dep: TermParamRef =>
        Some(argMap(dep.binder)(dep.paramNum))
      case dep: ThisType if dep.cls == fn.symbol.owner =>
        val Select(qual, _) = fn: @unchecked // TODO can we use fn instead?
        Some(qual)
      case _ =>
        None

    def recordDeps(formal: Type, actual: Tree) =
      def captures = formal.captureSet
      for dep <- captures.elems.toList do
        val referred = argOfDep(dep)
        deps(actual) ++= referred

    inline def isLocalRef(x: Capability): Boolean = x.isInstanceOf[TermParamRef]

    def resultArgCaptures(tpe: Type): Refs =
      def collectRefs(args: List[Type], res: Type) =
        args.foldLeft(resultArgCaptures(res)): (refs, arg) =>
          refs ++ arg.captureSet.elems
      tpe match
        case defn.FunctionOf(args, resultType, isContextual) =>
          collectRefs(args, resultType)
        case defn.RefinedFunctionOf(mt) =>
          collectRefs(mt.paramInfos, mt.resType)
        case CapturingType(parent, refs) =>
          resultArgCaptures(parent) ++ tpe.boxedCaptureSet.elems
        case _ =>
          emptyRefs

    for (mt, args) <- mtpsWithArgs; (formal, arg) <- mt.paramInfos.zip(args) do
      recordDeps(formal, arg)

    val resultType = mtpe.finalResultType
    val resultCaptures =
      (resultArgCaptures(resultType) ++ resultType.deepCaptureSet.elems).filter(!isLocalRef(_))
      // See i23726.scala why deepCaptureSet is needed here.
    val resultPeaks = resultCaptures.allPeaks
    capt.println(i"deps for $app = ${deps.toList}")
    (deps, resultPeaks)
  end dependencies

  /** Decompose an application into a function prefix and a list of argument lists.
   *  If some of the arguments need a separation check because they are capture polymorphic,
   *  perform a separation check with `checkApply`
   */
  private def traverseApply(app: Tree)(using Context): Unit =
    def recur(tree: Tree, argss: List[List[Tree]]): Unit = tree match
      case Apply(fn, args) => recur(fn, args :: argss)
      case TypeApply(fn, args) => recur(fn, argss) // skip type arguments
      case _ =>
        if argss.nestedExists(_.needsSepCheck) then
          val (deps, resultPeaks) = dependencies(tree, argss, app)
          checkApply(tree, argss.flatten, app, deps, resultPeaks)
    recur(app, Nil)

  /** Is `tree` an application of caps.unsafe.unsafeAssumeSeparate?
   *  or a synthetic application of throw new MatchError(...)?
   */
  def isAssumedSeparate(tree: Tree)(using Context): Boolean = tree match
    case tree: Apply =>
      tree.symbol == defn.Caps_unsafeAssumeSeparate
      || tree.symbol == defn.throwMethod
          && tree.span.isZeroExtent
          && tree.args.head.tpe.classSymbol == defn.MatchErrorClass
    case _ => false

  def pushDef(tree: ValOrDefDef, hiddenByDef: Refs)(using Context): Unit =
    defsShadow ++= hiddenByDef
    previousDefs = DefInfo(tree, tree.symbol, hiddenByDef, hiddenByDef.allPeaks) :: previousDefs

  /** Check (result-) type of `tree` for separation conditions using `checkType`.
   *  Excluded are parameters and definitions that have an =unsafeAssumeSeparate
   *  application as right hand sides.
   *  Also excluded are local temps marked by `LiftCoverage`, which are aliases
   *  introduced solely to preserve coverage evaluation order.
   *  Hidden sets of checked definitions are added to `defsShadow`.
   */
  def checkValOrDefDef(tree: ValOrDefDef)(using Context): Unit =
    val sym = tree.symbol
    if !sym.isOneOf(TermParamOrAccessor)
       && !sym.needsResultRefinement
       && !isAssumedSeparate(tree.rhs)
       && !isCoverageLiftedTemp(tree)
    then
      capt.println(i"sep check def $sym: ${tree.tpt.nuType} with ${spanCaptures(tree.tpt).transHiddenSet.directFootprint}")
      checkType(tree.tpt, sym)
      pushDef(tree, spanCaptures(tree.tpt).transHiddenSet.deductSymRefs(sym))

  def inSection[T](op: => T)(using Context): T =
    val savedDefsShadow = defsShadow
    val savedPreviousDefs = previousDefs
    try op
    finally
      previousDefs = savedPreviousDefs
      defsShadow = savedDefsShadow

  def traverseSection[T](tree: Tree)(using Context) = inSection(traverseChildren(tree))

  /** Should separatiion checking be disabled for the body of this method?
   */
  def skippable(sym: Symbol)(using Context): Boolean =
    sym.isInlineMethod
      // We currently skip inline method bodies since these seem to generate
      // spurious recheck completions. Test case is i20237.scala
    || sym.is(Synthetic) && sym.name.startsWith("_")
      // Approximation of case class getters _1, _2, ... . We can't separation check them
      // or colltest5/CollectionStrawManCC5_1.scala would fail with an error in
      // case class Filter. TODO Investigate to decide what needs to be done
      //  - Can we make the accessors work somehow?
      //  - If not, should we disable just accessors or all synthetic methods?
      // Reporting an error in a synthetic method is very frustrating since we don't have
      // a position with source code to show. On the other hand, skipping all synthetic members
      // might cause soundness issues.

  /** Run `op` for code that runs later than where it is defined: the body of a
   *  method or class, or the right-hand side of a lazy val. Assignments in it do
   *  not make variables of the enclosing code available again.
   */
  private def inVarScope(op: => Unit): Unit =
    val savedState = varState
    val savedEver = everVars
    everVars = VarState.empty
    try op
    finally
      varState = savedState
      everVars = savedEver

  /** Traverse `alts` as alternatives that are all entered in the current state,
   *  such as the branches of a conditional. Afterwards, variables are in the join
   *  of the states the alternatives end in, and in the state before if none of
   *  them may run. Everything an alternative consumed is consumed.
   */
  private def traverseAlternatives(alts: List[Tree], mayBeSkipped: Boolean = false)(using Context): Unit =
    val before = varState
    var after = if mayBeSkipped then before else VarState.empty
    val consumedSets =
      for alt <- alts yield
        varState = before
        val cs = consumed.segment(traverse(alt))
        after = after.join(varState)
        cs
    consumedSets.foreach(consumed ++= _)
    varState = if alts.isEmpty then before else after

  /** The by-name arguments enclosing the current traversal point */
  private var byNameArgs: List[Tree] = Nil

  /** Does the method that `fn` refers to take by-name parameters? */
  private def hasByNameParams(fn: Tree)(using Context): Boolean = fn.tpe.widen match
    case mt: MethodType => mt.paramInfos.exists(_.isInstanceOf[ExprType])
    case _ => false

  /** Run `op` for by-name argument `arg`, which may be evaluated later, more than
   *  once, or not at all
   */
  private def inByNameArg(arg: Tree)(op: => Unit): Unit =
    byNameArgs = arg :: byNameArgs
    try inVarScope(op)
    finally byNameArgs = byNameArgs.tail

  /** The local mutable variables referred to in `tree` */
  private def varsIn(tree: Tree)(using Context): Set[Symbol] =
    tree.deepFold(Set.empty[Symbol]): (vars, t) =>
      t match
        case t: Ident if t.symbol.isMutableVar => vars + t.symbol
        case _ => vars

  /** The ways in which a loop may store values where a later iteration can
   *  reach them. Values are represented by the symbols defined in the loop
   *  that refer to them.
   *  @param roots  values that may be stored outside the loop: the variable or
   *                field each is assigned to, or NoSymbol if it is passed to a call
   *                that may store it outside, and the symbols that refer to it
   *  @param edges  values stored in other values: the symbols that refer to the
   *                containers, and the symbols that refer to the stored values
   */
  private class LoopStores(roots: List[(Symbol, Set[Symbol])], edges: List[(Set[Symbol], Set[Symbol])]):

    /** The symbols whose values may be stored outside the loop, other than by an
     *  assignment to `except`. What is stored in a stored value is stored too.
     */
    def stored(except: Symbol)(using Context): Set[Symbol] =
      val storedIn = mutable.HashMap[Symbol, mutable.ListBuffer[Set[Symbol]]]()
      for (containers, values) <- edges; container <- containers do
        storedIn.getOrElseUpdate(container, mutable.ListBuffer()) += values
      val result = mutable.Set[Symbol]()
      val todo = mutable.Stack[Symbol]()
      def add(syms: Set[Symbol]) =
        for sym <- syms do
          if result.add(sym) then todo.push(sym)
      for (target, syms) <- roots do
        if !(target.exists && target == except) then add(syms)
      while todo.nonEmpty do
        for values <- storedIn.getOrElse(todo.pop(), Nil) do add(values)
      result.toSet

  /** The ways in which `loop`, which defines `locals`, may store values. This is
   *  approximated syntactically, since the type of a call does not say whether it
   *  keeps what it is passed: a value whose symbol occurs in the receiver or an
   *  argument, in any argument list, of a call may be stored in any other receiver or argument with a
   *  writable capability, and in anything that the called local method or
   *  function uses. Values passed to consume parameters are not counted as
   *  stored, since they cannot be used again. A definition stores the values its
   *  right-hand side refers to.
   */
  private def loopStores(loop: Tree, locals: Set[Symbol])(using Context): LoopStores =
    def isShared(ref: Capability) = ref.stripReadOnly.isKnownClassifiedAs(defn.Caps_SharedCapability)
    def writableFootprint(tree: Tree) =
      val refs = spanCaptures(tree)
      (refs ++ refs.transHiddenSet).directFootprint.filter(ref => !isShared(ref) && (ref.stripReadOnly eq ref))
    def localsIn(tree: Tree): Set[Symbol] =
      tree.deepFold(Set.empty[Symbol]): (syms, t) =>
        t match
          case t: Ident if locals.contains(t.symbol) => syms + t.symbol
          case _ => syms
    val roots = mutable.ListBuffer[(Symbol, Set[Symbol])]()
    val edges = mutable.ListBuffer[(Set[Symbol], Set[Symbol])]()
    loop.foreachSubTree:
      case Assign(lhs, rhs) =>
        if locals.contains(lhs.symbol) then edges += ((Set(lhs.symbol), localsIn(rhs)))
        else roots += ((lhs.symbol, localsIn(rhs)))
      case tree: ValOrDefDef if !tree.rhs.isEmpty =>
        edges += ((Set(tree.symbol), localsIn(tree.rhs)))
      case call: Apply if !call.tpe.isInstanceOf[MethodOrPoly] =>
        // The arguments of all argument lists of a complete call, each with
        // whether it may be stored, which it may not if it is consumed
        def arguments(tree: Tree): List[(Tree, Boolean)] = tree match
          case Apply(fn, args) =>
            val formals = fn.tpe.widen match
              case mt: MethodType => mt.paramInfos
              case _ => Nil
            arguments(fn) ++ args.zipWithIndex.map: (arg, i) =>
              (arg, !formals.lift(i).exists(_.hasAnnotation(defn.ConsumeAnnot)))
          case TypeApply(fn, _) => arguments(fn)
          case _ => Nil
        val callee = methPart(call) match
          case fn @ Select(qual, _) if qual.isTerm => (qual, !fn.symbol.isConsume) :: Nil
          case fn: Ident => (fn, false) :: Nil // a local method stores in what it uses
          case _ => Nil
        val parts = (callee ++ arguments(call)).map: (tree, mayBeStored) =>
          (localsIn(tree), mayBeStored, writableFootprint(tree))
        for
          ((values, mayBeStored, _), i) <- parts.zipWithIndex if mayBeStored && values.nonEmpty
          ((_, _, writable), j) <- parts.zipWithIndex if j != i && !writable.isEmpty
        do
          if writable.exists(!isIterationLocal(_, locals)) then roots += ((NoSymbol, values))
          else edges += ((writable.toList.map(rootSymbol).toSet, values))
      case _ =>
    LoopStores(roots.toList, edges.toList)

  /** Traverse `tree` and perform separation checks everywhere */
  def traverse(tree: Tree)(using Context): Unit =
    if !isAssumedSeparate(tree) then trace(i"checking separate $tree"):
      traverseNode(tree)
      // The code after an expression of type Nothing is not reached
      if tree.isTerm && !tree.isDef && tree.tpe.widen.isNothingType then
        varState = VarState.empty

  private def traverseNode(tree: Tree)(using Context): Unit =
    checkUse(tree)
    tree match
      case tree @ Select(qual, _) if tree.symbol.is(Method) && tree.symbol.isConsume =>
        traverseChildren(tree)
        val role = TypeRole.Qualifier(qual, tree.symbol)
        checkConsumedRefs(
            spanCaptures(qual).directFootprint.nonPeaks, qual.nuType, role,
            i"call prefix of consume ${tree.symbol} refers to", qual.srcPos)
        val v = consumableVar(qual)
        if v.exists then consumeVar(v, qual, qual.srcPos, role)
      case Apply(Select(lhs, _), rhs :: Nil)
      if tree.symbol == defn.Boolean_&& || tree.symbol == defn.Boolean_|| =>
        // The right operand may not be evaluated
        traverse(lhs)
        traverseAlternatives(rhs :: Nil, mayBeSkipped = true)
      case tree @ Apply(fn, args) if hasByNameParams(fn) =>
        traverse(fn)
        val formals = fn.tpe.widen.asInstanceOf[MethodType].paramInfos
        for (arg, formal) <- args.lazyZip(formals) do
          if formal.isInstanceOf[ExprType] then inByNameArg(arg)(traverse(arg))
          else traverse(arg)
        tree.tpe match
          case _: MethodOrPoly =>
          case _ => traverseApply(tree)
      case tree: GenericApply =>
        traverseChildren(tree)
        tree.tpe match
          case _: MethodOrPoly =>
          case _ => traverseApply(tree)
      case tree @ Assign(lhs, rhs) =>
        lhs match
          case lhs: Ident if lhs.symbol.isMutableVar =>
            // The right-hand side is evaluated before the variable is written,
            // so it is checked while a consumed variable is still unavailable.
            // After the write, the variable holds a new value and is available
            // again, and aliases of its old value no longer refer to it.
            traverse(rhs)
            assignVar(lhs.symbol, rhs, tree)
            traverse(lhs)
          case Select(qual, _) =>
            // A field's prefix is evaluated before the right-hand side
            traverse(qual)
            traverse(rhs)
            assignVar(lhs.symbol, rhs, tree)
            checkUse(lhs)
          case _ =>
            traverseChildren(tree)
        checkAssign(tree)
      case _: Block | _: Template =>
        traverseSection(tree)
      case tree: ValDef =>
        if tree.symbol.is(Lazy) then
          // The right-hand side runs later, so assignments in it do not make
          // variables available again here.
          inVarScope(traverseChildren(tree))
        else traverseChildren(tree)
        if tree.symbol.isMutableVar && !tree.rhs.isEmpty then
          assignVar(tree.symbol, tree.rhs, tree)
        if tree.symbol.isOneOf(Synthetic | Case) && !tree.symbol.is(Mutable) then
          val v = consumableVar(tree.rhs)
          if v.exists then
            varState = varState.copy(aliases = varState.aliases.updated(tree.symbol, v))
            remember(VarState.empty.copy(aliases = Map(tree.symbol -> v)))
        if !tree.name.is(WildcardParamName) then
          checkValOrDefDef(tree)
      case tree: DefDef =>
        if skippable(tree.symbol) then
          capt.println(i"skipping sep check of ${tree.symbol}")
        else
          inSection:
            consumed.segment:
              inVarScope:
                for params <- tree.paramss; case param: ValDef <- params do
                  pushDef(param, emptyRefs)
                traverseChildren(tree)
        checkValOrDefDef(tree)
      case If(cond, thenp, elsep) =>
        traverse(cond)
        traverseAlternatives(List(thenp, elsep))
      case tree @ Labeled(bind, expr) =>
        val returns = mutable.ListBuffer[(ConsumedSet, VarState)]()
        openLabeled = (bind.name, returns) :: openLabeled
        try traverse(expr)
        finally openLabeled = openLabeled.tail
        for (cs, state) <- returns do
          consumed ++= cs
          varState = varState.join(state)
      case Return(expr, from) =>
        val retConsumed = consumed.segment(traverse(expr))
        from match
          case Ident(name) =>
            for (lbl, returns) <- openLabeled do
              if lbl == name then returns += ((retConsumed, varState))
          case _ =>
        varState = VarState.empty // the code after a return is not reached
      case Match(sel, cases) =>
        // Matches without returns might still be kept after pattern matching to
        // encode table switches.
        traverse(sel)
        traverseAlternatives(cases)
      case tree: Try =>
        traverseTry(tree)
      case tree: TypeDef if tree.symbol.isClass =>
        consumed.segment:
          inVarScope:
            traverseChildren(tree)
      case tree: WhileDo =>
        traverseWhile(tree)
      case _ =>
        traverseChildren(tree)

  /** Traverse a try. A handler or the finalizer can be entered from any point in
   *  the block, so they see every variable consumed in it, even if it was
   *  assigned again later in the block, and every value a variable had in it.
   */
  private def traverseTry(tree: Try)(using Context): Unit =
    val Try(block, cases, finalizer) = tree
    val stateBefore = varState
    val savedEver = everVars
    everVars = VarState.empty
    traverse(block)
    val handlerState = stateBefore.join(varState).join(everVars)
    var stateAfter = varState
    for cas <- cases do
      varState = handlerState
      traverse(cas)
      stateAfter = stateAfter.join(varState)
    if finalizer.isEmpty then varState = stateAfter
    else
      // The finalizer is checked in every state it can be entered in. The
      // code after the try is reached only if the block or a handler
      // completed, so it sees the finalizer's effect on that state.
      // `everVars` now also has what the handlers consumed
      val finalizerStart = handlerState.join(stateAfter).join(everVars)
      val blockEver = everVars
      everVars = VarState.empty
      val finalizerVars = varsIn(finalizer)
      varState = finalizerStart.copy(unassigned = finalizerStart.unassigned ++ finalizerVars)
      traverse(finalizer)
      // The variables still in `unassigned` are those the finalizer may not assign
      val assignedInFinalizer = finalizerVars -- varState.unassigned
      val consumedInFinalizer = varState.consumed.filter((v, _) => everVars.consumed.contains(v))
      // Of the other variables, the finalizer only changes those it assigns.
      // Aliases defined in it are out of scope after it.
      val contentsInFinalizer = varState.contents.filter((v, _) => assignedInFinalizer.contains(v))
      varState = stateAfter.without(assignedInFinalizer)
        .join(VarState(consumedInFinalizer, contentsInFinalizer, Map.empty, Set.empty))
      everVars = blockEver.join(everVars)
    everVars = savedEver.join(everVars)

  /** Run `op` in an exploratory pass, which discards its errors, and undo its
   *  effect on the state of the traversal. Consumptions in the pass are undone.
   *  Returns in the pass are dropped, which assumes that no return in a loop body
   *  refers to a label outside the loop. Breaks from `boundary` reach the
   *  separation checker as throws.
   */
  private def exploratory[T](op: Context ?=> T)(using Context): T =
    val savedState = varState
    val savedEver = everVars
    val savedAtStart = consumedAtStart
    val savedLabeled = openLabeled
    everVars = VarState.empty
    consumedAtStart = mutable.Map()
    openLabeled = openLabeled.map((name, _) => (name, mutable.ListBuffer()))
    try
      var result: Option[T] = None
      consumed.segment:
        result = Some(op(using ctx.fresh.setReporter(StoreReporter(null))))
      result.get
    finally
      varState = savedState
      everVars = savedEver
      consumedAtStart = savedAtStart
      openLabeled = savedLabeled

  /** Traverse a while loop. Variables are in the same state at the start of
   *  every iteration: the state before the loop, joined with what an iteration
   *  leaves, as computed by an exploratory pass over the loop.
   */
  private def traverseWhile(tree: WhileDo)(using Context): Unit =
    val WhileDo(cond, body) = tree
    lazy val locals = definedIn(tree)
    lazy val stores = loopStores(tree, locals)

    def isInLoop(origin: Tree) = origin.span.exists && tree.span.contains(origin.span)

    /** The symbols whose values the loop may store outside of it, except in
     *  variable `v`
     */
    val storedExcept = mutable.HashMap[Symbol, Set[Symbol]]()
    def storedBesides(v: Symbol) = storedExcept.getOrElseUpdate(v, stores.stored(v))

    /** Is `ref` created afresh in each iteration, and not stored where a later
     *  iteration can reach it, other than in variable `v`?
     */
    def isFresh(ref: Capability, v: Symbol) = iterationRoots(ref, locals) match
      case null => false
      case roots => !roots.exists(storedBesides(v).contains)

    /** Can `ref`, consumed with `origin`, be consumed in every iteration? This is
     *  the case if it is created afresh in each iteration, or if it is consumed
     *  as what a variable holds and it was stored there before the loop. In the
     *  latter case, it is consumed at most once, since the variable must be
     *  assigned before it can be consumed again.
     */
    def isConsumableInLoop(ref: Capability, origin: ContentOrigin | Null) = origin match
      case (stored, v) => !isInLoop(stored) || isFresh(ref, v)
      case null => isFresh(ref, NoSymbol)

    /** Was a capability consumed with `origin` stored in a variable before the loop? */
    def isStoredBefore(origin: ContentOrigin | Null) = origin match
      case (stored, _) => !isInLoop(stored)
      case null => false

    /** Check one iteration that starts in state `start`, where `fromEarlier`
     *  are the variables that earlier iterations may have consumed while they
     *  held their value from before the loop. Returns the states after the
     *  condition and at the end of the iteration.
     */
    def checkIteration(start: VarState, fromEarlier: ConsumedVars)(using Context): (VarState, VarState) =
      // Of the capabilities that earlier iterations stored in variables, only
      // those created outside the loop are relevant here. The others are
      // created again by this iteration.
      varState = start.copy(contents = start.contents.transform: (v, cs) =>
        cs.filter((ref, origin) => !isInLoop(origin) || !isFresh(ref, v)))
      var stateAfterCond = varState
      val loopConsumed = consumed.segment:
        for (v, loc) <- fromEarlier; (ref, origin) <- varState.contents.getOrElse(v, Map.empty) do
          if !isInLoop(origin) then consumed.put(ref, loc, (origin, v))
        traverse(cond)
        stateAfterCond = varState
        traverse(body)
      val consumedRefs = (0 until loopConsumed.size).map: i =>
        (loopConsumed.refs(i), loopConsumed.locs(i), loopConsumed.origins(i))
      consumedRefs.find((ref, _, origin) => !isConsumableInLoop(ref, origin)) match
        case Some((ref, loc, _)) => consumeInLoopError(ref, loc)
        case None =>
      // Capabilities from before the loop stay consumed after it
      for (ref, loc, origin) <- consumedRefs do
        if isStoredBefore(origin) then consumed.put(ref, loc, origin)
      (stateAfterCond, varState)

    /** The effect of an iteration of the loop, if it is entered in `before`.
     *  It is computed by an exploratory pass whose errors are discarded, and
     *  cached, so that each nested loop is explored only once.
     */
    def summary(before: VarState)(using Context): LoopSummary =
      loopSummaries.getOrElseUpdate((tree, before.aliases), exploratory:
        val vars = varsIn(tree) ++ before.aliases.values
        val (afterCond, atEnd) = checkIteration(VarState(Map.empty, Map.empty, before.aliases, vars), Map.empty)
        LoopSummary(vars, afterCond, atEnd, consumedAtStart.nn.toMap, everVars))

    val loopSummary = summary(varState)
    val start = loopSummary.iterationStart(varState)
    val stateAfterCond =
      if exploring then
        // The loop's own effect is taken from its summary
        for (v, loc) <- loopSummary.consumedAtStart do noteConsumedAtStart(v, loc)
        remember(loopSummary.everVars)
        loopSummary.afterLoop(start)
      else checkIteration(start, loopSummary.consumedAtStart)._1
    varState = stateAfterCond.without(locals)
end SepCheck
