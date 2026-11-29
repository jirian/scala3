import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable

class Slice extends Mutable:
  update def fill(b: Byte): Unit = ()

def split(consume s: Slice^, n: Int): (Slice^, Slice^) = ???
def send(consume s: Slice^): Unit = ()

class Buffer[T] extends Mutable:
  consume def append(x: T): Buffer[T]^ = this

// A variable of the iteration holds a value created in that iteration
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
    h.fill(0)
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

// Each loop is explored once, so deeply nested loops are checked in linear time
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

// Nested loops entered in many different states
def nestedLoopsManyStates(n: Int): Unit =
  var i = 0
  var r1: Slice^ = Slice()
  var r2: Slice^ = Slice()
  var r3: Slice^ = Slice()
  var r4: Slice^ = Slice()
  var r5: Slice^ = Slice()
  var r6: Slice^ = Slice()
  var r7: Slice^ = Slice()
  var r8: Slice^ = Slice()
  var r9: Slice^ = Slice()
  var r10: Slice^ = Slice()
  var r11: Slice^ = Slice()
  var r12: Slice^ = Slice()
  var r13: Slice^ = Slice()
  var r14: Slice^ = Slice()
  var r15: Slice^ = Slice()
  var r16: Slice^ = Slice()
  r1 = Slice()
  while i < n do
    r2 = Slice()
    while i < n do
      r3 = Slice()
      while i < n do
        r4 = Slice()
        while i < n do
          r5 = Slice()
          while i < n do
            r6 = Slice()
            while i < n do
              r7 = Slice()
              while i < n do
                r8 = Slice()
                while i < n do
                  r9 = Slice()
                  while i < n do
                    r10 = Slice()
                    while i < n do
                      r11 = Slice()
                      while i < n do
                        r12 = Slice()
                        while i < n do
                          r13 = Slice()
                          while i < n do
                            r14 = Slice()
                            while i < n do
                              r15 = Slice()
                              while i < n do
                                r16 = Slice()
                                while i < n do
                                  i += 1
                                r16 = Slice(); send(r16)
                              r15 = Slice(); send(r15)
                            r14 = Slice(); send(r14)
                          r13 = Slice(); send(r13)
                        r12 = Slice(); send(r12)
                      r11 = Slice(); send(r11)
                    r10 = Slice(); send(r10)
                  r9 = Slice(); send(r9)
                r8 = Slice(); send(r8)
              r7 = Slice(); send(r7)
            r6 = Slice(); send(r6)
          r5 = Slice(); send(r5)
        r4 = Slice(); send(r4)
      r3 = Slice(); send(r3)
    r2 = Slice(); send(r2)

// A variable that holds a consume parameter, consumed once in a loop
def consumeParamThroughVar(consume buf: Slice^, n: Int): Slice^ =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, 4)
    h.fill(0)
    rest = r
    i += 1
  rest.fill(0)
  rest

// A loop-local variable that receives the value of an outer variable
def moveIntoLoopLocal(n: Int): Unit =
  var rest: Slice^ = Slice()
  var i = 0
  while i < n do
    var x: Slice^ = rest
    send(x)
    rest = Slice()
    i += 1

// A finalizer that assigns the variable ends the aliases of its old value
def twoArgs(b: Int, consume a: Slice^): Unit = ()
def assignedInFinalizer(): Unit =
  var x: Slice^ = Slice()
  twoArgs(a = x, b = try 1 finally x = Slice())
  x.fill(0)
