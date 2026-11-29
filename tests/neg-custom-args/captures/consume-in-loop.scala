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

// A field of a loop-local alias of an outer capability
class Box(val s: Slice^)
def fieldOfAlias(n: Int, consume b: Box^): Unit =
  var i = 0
  while i < n do
    val x = b
    send(x.s) // error
    i += 1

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

class Store[T](init: T) extends Mutable:
  var x: T = init
  update def put(s: T): Unit = x = s
  def get: T = x

// A value stored in an outer mutable object is not local to the iteration
def storedInOuterStore(n: Int): Unit =
  val cell: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    cell.get.fill(0)
    val s: Slice^ = Slice()
    cell.put(s)
    send(s) // error
    i += 1

def storedInOuterArray(n: Int): Unit =
  val arr: Array[Slice^]^ = Array(Slice())
  var i = 0
  while i < n do
    arr(0).fill(0)
    val s: Slice^ = Slice()
    arr(0) = s
    send(s) // error
    i += 1

// Stores through a loop-local alias of an outer object
def storedThroughAlias(n: Int): Unit =
  val outer: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    outer.get.fill(0)
    val al = outer
    val s: Slice^ = Slice()
    al.put(s)
    send(s) // error
    i += 1

// Stores in a loop-local object that is then stored outside
def storedInLocalThenOuterVar(n: Int): Unit =
  var outer: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    outer.get.fill(0)
    val c: Store[Slice^]^ = Store[Slice^](Slice())
    val s: Slice^ = Slice()
    c.put(s)
    outer = c
    send(s) // error
    i += 1

def storedInLocalThenOuterStore(n: Int): Unit =
  val outer: Store[Store[Slice^]^]^ = Store[Store[Slice^]^](Store[Slice^](Slice()))
  var i = 0
  while i < n do
    outer.get.get.fill(0)
    val c: Store[Slice^]^ = Store[Slice^](Slice())
    val s: Slice^ = Slice()
    c.put(s)
    outer.put(c)
    send(s) // error
    i += 1

// Stores through a consume method whose result is assigned outside
class Buf[T] extends Mutable:
  consume def append(x: T): Buf[T]^ = this
  def head: T = ???

def storedByConsumeMethod(n: Int): Unit =
  var b: Buf[Slice^]^ = Buf()
  var i = 0
  while i < n do
    b.head.fill(0)
    val s: Slice^ = Slice()
    b = b.append(s)
    send(s) // error
    i += 1

// Values stored inside other values, such as options and lists
def storedInOption(n: Int): Unit =
  val cell: Store[Option[Slice^]]^ = Store[Option[Slice^]](None)
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    cell.put(Some(s))
    send(s) // error
    i += 1

def storedInList(n: Int): Unit =
  var list: List[Slice^] = Nil
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    list = s :: list
    send(s) // error
    i += 1

// A store that keeps a read-only reference
def storedReadOnly(n: Int): Unit =
  val cell: Store[Slice^{caps.any.rd}]^ = Store[Slice^{caps.any.rd}](Slice())
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    cell.put(s)
    send(s) // error
    i += 1

// A local method or closure that stores the value
def storedByLocalMethod(n: Int): Unit =
  val cell: Store[Slice^]^ = Store[Slice^](Slice())
  def stash(x: Slice^): Unit = cell.put(x)
  var i = 0
  while i < n do
    cell.get.fill(0)
    val s: Slice^ = Slice()
    stash(s)
    send(s) // error
    i += 1

// An object created in the loop that holds the value and is stored outside
def storedInLocalObject(n: Int): Unit =
  val outer: Store[Store[Slice^]^]^ = Store[Store[Slice^]^](Store[Slice^](Slice()))
  var i = 0
  while i < n do
    outer.get.get.fill(0)
    val s: Slice^ = Slice()
    val c: Store[Slice^]^ = Store[Slice^](s)
    outer.put(c)
    send(s) // error
    i += 1

def storedByClosure(n: Int): Unit =
  val cell: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    val f = () => cell.put(s)
    send(s) // error
    i += 1

// Passing the value to a call that also gets an exclusive capability from
// outside the loop counts as storing it, since the call's type does not say
// whether it keeps the value
class Log extends Mutable:
  update def write(s: Slice^{caps.any.rd}): Unit = ()
def logged(log: Log^, n: Int): Unit =
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    log.write(s)
    send(s) // error
    i += 1

// A store through a call with several argument lists
def keep[T](x: T)(st: Store[T]^): Unit = st.put(x)
def storedByCurriedCall(n: Int): Unit =
  val cell: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    cell.get.fill(0)
    val s: Slice^ = Slice()
    keep[Slice^](s)(cell)
    send(s) // error
    i += 1

def keepGiven[T](x: T)(using st: Store[T]^): Unit = st.put(x)
def storedByUsingClause(n: Int): Unit =
  val cell: Store[Slice^]^ = Store[Slice^](Slice())
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    keepGiven[Slice^](s)(using cell)
    send(s) // error
    i += 1
