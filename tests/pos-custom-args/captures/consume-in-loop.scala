import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable

class Slice extends Mutable:
  update def fill(b: Byte): Unit = ()

def split(consume s: Slice^, n: Int): (Slice^, Slice^) = ???
def send(consume s: Slice^): Unit = ()

class Buffer[T] extends Mutable:
  consume def append(x: T): Buffer[T]^ = this

// A value created in an iteration can be consumed in that iteration
def fresh(n: Int): Unit =
  var i = 0
  while i < n do
    val s = Slice()
    send(s)
    i += 1

def freshHalves(n: Int): Unit =
  var i = 0
  while i < n do
    val (h, r) = split(Slice(), 4)
    send(h)
    send(r)
    i += 1

def varInLoop(n: Int): Unit =
  var i = 0
  while i < n do
    var x: Slice^ = Slice()
    send(x)
    i += 1

// A consumed variable can be used again once it is assigned a new value
def reassign(consume buf: Slice^): Unit =
  var rest: Slice^ = buf
  send(rest)
  rest = Slice()
  rest.fill(0)

def reassignInBranch(consume buf: Slice^, c: Boolean): Unit =
  var rest: Slice^ = buf
  if c then
    send(rest)
    rest = Slice()
  rest.fill(0)

def reassignInBothBranches(consume buf: Slice^, c: Boolean): Unit =
  var rest: Slice^ = buf
  send(rest)
  if c then rest = Slice() else rest = Slice()
  rest.fill(0)

def reassignInAllCases(consume buf: Slice^, i: Int): Unit =
  var rest: Slice^ = buf
  send(rest)
  i match
    case 0 => rest = Slice()
    case _ => rest = Slice()
  rest.fill(0)

def reassignAfterTry(consume buf: Slice^): Unit =
  var rest: Slice^ = buf
  try send(rest)
  finally rest = Slice()
  rest.fill(0)

// A variable consumed in a loop is fine if it is assigned before the iteration ends
def chunks(consume buf: Slice^, k: Int, n: Int): Slice^ =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, k)
    send(h)
    rest = r
    i += 1
  rest

def nested(n: Int): Unit =
  var rest: Slice^ = Slice()
  var i = 0
  while i < n do
    var j = 0
    while j < n do
      send(rest)
      rest = Slice()
      j += 1
    i += 1
  rest.fill(0)

def appendAll(consume buf: Buffer[Int]^, n: Int): Buffer[Int]^ =
  var b: Buffer[Int]^ = buf
  var i = 0
  while i < n do
    b = b.append(i)
    i += 1
  b

// Each iteration assigns the variable before consuming it
def assignThenConsume(n: Int): Unit =
  var rest: Slice^ = Slice()
  var i = 0
  while i < n do
    rest = Slice()
    send(rest)
    i += 1

// A closure over a variable of the iteration
def loopLocalVarInClosure(n: Int): Unit =
  def run(consume f: () => Unit): Unit = ()
  var i = 0
  while i < n do
    var x = 0
    run(() => x += 1)
    i += 1

// Cases and early exits that consume the variable do not affect the other paths
def consumeInOneCase(o: Option[Int]): Unit =
  var rest: Slice^ = Slice()
  o match
    case Some(_) => send(rest)
    case None => rest.fill(0)

def earlyReturn(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  if c then
    send(rest)
    return
  rest.fill(0)

def earlyThrow(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  if c then
    send(rest)
    throw Exception()
  rest.fill(0)

// Values without exclusive capabilities are not consumed
class Logger extends caps.SharedCapability:
  def log(): Unit = ()

def sharedVar(): Unit =
  def keep(consume l: Logger^): Unit = ()
  var l: Logger^ = Logger()
  keep(l)
  l.log()

def pureVar(): Int =
  def take(consume xs: IterableOnce[Int]^): Int = 0
  var xs: List[Int] = List(1, 2)
  take(xs)
  xs.size

def frozenVar(): Unit =
  var a: Array[Int] = Array(1)
  val b = caps.freeze(a)
  println(a(0))

// The code after try/finally is reached only if the block completed
def afterTryFinally(): Unit =
  var rest: Slice^ = Slice()
  try
    send(rest)
    rest = Slice()
  finally println()
  rest.fill(0)

def unimplemented(c: Boolean): Unit =
  var rest: Slice^ = Slice()
  if c then
    send(rest)
    ???
  rest.fill(0)

// An alias of the old value does not refer to the variable after it is assigned
def namedArgumentThenAssign(): Unit =
  def take(n: Int, consume s: Slice^): Unit = ()
  var rest: Slice^ = Slice()
  take(s = rest, n = { rest = Slice(); 4 })
  rest.fill(0)

// Deeply nested loops are checked in time polynomial in the nesting depth
def nestedLoops(n: Int): Unit =
  var r1: Slice^ = Slice(); var r2: Slice^ = Slice(); var r3: Slice^ = Slice()
  var r4: Slice^ = Slice(); var r5: Slice^ = Slice(); var r6: Slice^ = Slice()
  var i = 0
  while i < n do
    r1 = Slice(); send(r1)
    while i < n do
      r2 = Slice(); send(r2)
      while i < n do
        r3 = Slice(); send(r3)
        while i < n do
          r4 = Slice(); send(r4)
          while i < n do
            r5 = Slice(); send(r5)
            while i < n do
              r6 = Slice(); send(r6)
              i += 1
            r6 = Slice()
          r5 = Slice()
        r4 = Slice()
      r3 = Slice()
    r2 = Slice()

// A nested loop that assigns before consuming
def nestedAssignThenConsume(n: Int): Unit =
  var w: Slice^ = Slice()
  var i = 0
  while i < n do
    var j = 0
    while j < n do
      w = Slice()
      send(w)
      j += 1
    i += 1
