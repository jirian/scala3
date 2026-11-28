import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable

class Slice extends Mutable:
  update def fill(b: Byte): Unit = ()

def split(consume s: Slice^, n: Int): (Slice^, Slice^) = ???
def send(consume s: Slice^): Unit = ()
def run(consume f: () => Unit): Unit = ()
def id(consume s: Slice^): Slice^ = s
def par(a: () => Unit, b: () => Unit): Unit = ()
def mayThrow(): Unit = ()

// A value created in an iteration but hiding a capability from outside the loop
def aliasOfOuter(consume buf: Slice^, n: Int): Unit =
  var i = 0
  while i < n do
    val h: Slice^ = buf
    send(h) // error
    i += 1

def outer(n: Int): Unit =
  val o: Slice^ = Slice()
  var i = 0
  while i < n do
    val (h, r) = split(o, 4) // error
    i += 1

// An outer capability consumed in a loop that also reassigns a variable
def outerAfterReassign(n: Int): Unit =
  var rest: Slice^ = Slice()
  val o: Slice^ = Slice()
  send(rest)
  var i = 0
  while i < n do
    rest = Slice()
    send(o) // error
    i += 1

// A variable consumed in a loop but not assigned again on every path
def notReassigned(consume buf: Slice^, n: Int): Unit =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, 4) // error
    send(h)
    i += 1

def reassignedSometimes(consume buf: Slice^, n: Int, c: Boolean): Unit =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, 4) // error
    send(h)
    if c then rest = r
    i += 1

def reassignedInInnerLoop(n: Int): Unit =
  var rest: Slice^ = Slice()
  var i = 0
  while i < n do
    send(rest) // error
    var j = 0
    while j < n do
      rest = Slice()
      j += 1
    i += 1

// The loop is left after its condition, before the body reassigns the variable
def consumedInCondition(n: Int): Unit =
  var rest: Slice^ = Slice()
  while { send(rest); n > 0 } do
    rest = Slice()
  rest.fill(0) // error

// Consuming a variable makes it unavailable until it is assigned again
def splitTwice(consume buf: Slice^): Unit =
  var rest: Slice^ = buf
  val (h1, r1) = split(rest, 4)
  val (h2, r2) = split(rest, 4) // error
  par(() => h1.fill(0), () => h2.fill(0))

def useAfterSend(consume buf: Slice^): Unit =
  var rest: Slice^ = buf
  send(rest)
  rest.fill(0) // error

def namedArgument(): Unit =
  var rest: Slice^ = Slice()
  split(n = 4, s = rest)
  rest.fill(0) // error

def readInOwnAssignment(consume buf: Slice^): Unit =
  var rest: Slice^ = buf
  send(rest)
  rest = id(rest) // error

def reassignedInOneBranch(consume buf: Slice^, c: Boolean): Unit =
  var rest: Slice^ = buf
  send(rest)
  if c then rest = Slice()
  rest.fill(0) // error

// A handler or finalizer can be entered before the variable is assigned again
def tryCatch(): Unit =
  var rest: Slice^ = Slice()
  try
    send(rest)
    mayThrow()
    rest = Slice()
  catch case _: Exception => ()
  rest.fill(0) // error

def tryFinally(): Unit =
  var rest: Slice^ = Slice()
  try
    send(rest)
    mayThrow()
    rest = Slice()
  finally rest.fill(0) // error

def withBreak(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  scala.util.boundary:
    send(rest)
    if c then scala.util.boundary.break()
    rest = Slice()
  rest.fill(0) // error

// A closure that captures the variable keeps it even if it is assigned again
def closureConsumed(): Unit =
  var n = 0
  run(() => n += 1)
  n = 0 // error

// A field of a loop-local alias of an outer capability
class Box(val s: Slice^)
def fieldOfAlias(n: Int, consume b: Box^): Unit =
  var i = 0
  while i < n do
    val x = b
    send(x.s) // error
    i += 1

// The right operand of `||` and `&&` may not run
def shortOr(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  send(rest)
  val ok = c || { rest = Slice(); true }
  rest.fill(0) // error

def shortAnd(c: Boolean, n: Int): Unit =
  var rest: Slice^ = Slice()
  var i = 0
  while i < n do
    send(rest) // error
    val ok = c && { rest = Slice(); true }
    i += 1

// Code that may run later or more than once cannot consume an outer variable
def inLazyVal(): Unit =
  var rest: Slice^ = Slice()
  lazy val l: Int = { send(rest); 1 } // error
  rest = Slice()
  println(l)

def inClosure(): Unit =
  var rest: Slice^ = Slice()
  val f = () => send(rest) // error
  f()
  f()

def consumedIterator(): Int =
  def take(consume xs: IterableOnce[Int]^): Int = 0
  var it: Iterator[Int]^ = Iterator(1, 2)
  take(it)
  it.size // error

// A field's prefix is evaluated before the right-hand side
class Cell extends Mutable:
  var n: Int = 0
def prefixFirst(c: Cell^): Unit =
  var rest: Slice^ = Slice()
  { send(rest); c }.n = { rest.fill(0); 1 } // error

// A pattern binder holds the value of the variable
def matchTwice(): Unit =
  var rest: Slice^ = Slice()
  rest match
    case s => send(s)
  send(rest) // error

def typedPatternTwice(): Unit =
  var rest: Slice^ = Slice()
  rest match
    case s: Slice => send(s)
  send(rest) // error

// A value of the iteration that is stored outside the loop is not local to it
def escapesIntoOuterVar(n: Int): Unit =
  var keep: Slice^ = Slice()
  var i = 0
  while i < n do
    keep.fill(0)
    val s: Slice^ = Slice()
    keep = s
    send(s) // error
    i += 1

// Assignments on some paths, or in deferred code, do not end an alias
def aliasAssignedInBranch(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  rest match
    case s =>
      if c then rest = Slice()
      send(s)
  rest.fill(0) // error

def aliasAssignedInClosure(): Unit =
  var rest: Slice^ = Slice()
  rest match
    case s =>
      val f = () => { rest = Slice() }
      send(s)
  rest.fill(0) // error
