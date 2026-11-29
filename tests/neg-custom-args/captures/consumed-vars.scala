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

// A variable consumed in a loop but not assigned again on every path
def notReassigned(consume buf: Slice^, n: Int): Unit =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, 4) // error
    h.fill(0)
    i += 1

def reassignedSometimes(consume buf: Slice^, n: Int, c: Boolean): Unit =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, 4) // error
    h.fill(0)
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

// A loop-local variable that holds a capability from outside the loop
def outerInLoopLocalVar(consume buf: Slice^, n: Int): Unit =
  var i = 0
  while i < n do
    var x: Slice^ = buf
    send(x) // error
    i += 1

// Consuming a variable consumes the value it holds
def consumedThroughTwoVars(): Unit =
  val o: Slice^ = Slice()
  locally:
    var x: Slice^ = o
    send(x)
  locally:
    var y: Slice^ = o // error
    send(y)

// Assigning a variable's value to a field moves it
class Holder extends Mutable:
  var f: Slice^ = Slice()
  update def steal(): Unit =
    var rest: Slice^ = Slice()
    f = rest
    rest.fill(0) // error

// Consuming a field of a variable's value consumes the variable
class Box(val s: Slice^)
def fieldOfVar(): Unit =
  var b: Box^ = Box(Slice())
  send(b.s)
  b.s.fill(0) // error

// A by-name argument may run more than once, or not at all
def maybe(c: Boolean)(x: => Unit): Unit = if c then x

def twice(x: => Unit): Unit = { x; x }

def assignedInByName(): Unit =
  var rest: Slice^ = Slice()
  send(rest)
  maybe(false) { rest = Slice() }
  rest.fill(0) // error

def consumedInByName(): Unit =
  var rest: Slice^ = Slice()
  twice(send(rest)) // error

// The body of a for loop is a closure, so it cannot consume an outer variable
def inForLoop(consume buf: Slice^, n: Int): Unit =
  var rest: Slice^ = buf
  for i <- 0 until n do
    val (h, r) = split(rest, 4) // error
    h.fill(0)
    rest = r

// A finalizer that does not assign a variable leaves its state from the block
def keptAfterFinalizer(): Unit =
  var x: Slice^ = Slice()
  try
    send(x)
  finally ()
  x.fill(0) // error

// The error names the consumption that reaches the use when the right operand is skipped
def consumedInRightOperand(c: Boolean): Unit =
  var x: Slice^ = Slice()
  send(x)
  c && { x = Slice(); send(x); true }
  x.fill(0) // error
