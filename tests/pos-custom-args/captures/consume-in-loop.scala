import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable

class Slice extends Mutable:
  update def fill(b: Byte): Unit = ()

def split(consume s: Slice^, n: Int): (Slice^, Slice^) = ???
def send(consume s: Slice^): Unit = ()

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

// A piece split off in an iteration can be consumed while the rest is kept
def chunks(consume buf: Slice^, k: Int, n: Int): Slice^ =
  var rest: Slice^ = buf
  var i = 0
  while i < n do
    val (h, r) = split(rest, k)
    send(h)
    rest = r
    i += 1
  rest

// A closure over a variable of the iteration
def loopLocalVarInClosure(n: Int): Unit =
  def run(consume f: () => Unit): Unit = ()
  var i = 0
  while i < n do
    var x = 0
    run(() => x += 1)
    i += 1

class Store[T](init: T) extends Mutable:
  var x: T = init
  update def put(s: T): Unit = x = s
  def get: T = x

// A loop-local object that holds the value but is not stored outside
def localStore(n: Int): Unit =
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    val c: Store[Slice^]^ = Store[Slice^](Slice())
    c.get.fill(0)
    send(s)
    i += 1

// A shared capability cannot store an exclusive one
def sharedLogger(n: Int): Unit =
  class Logger extends caps.SharedCapability:
    def log(s: Slice^{caps.any.rd}): Unit = ()
  val log = Logger()
  var i = 0
  while i < n do
    val s: Slice^ = Slice()
    log.log(s)
    send(s)
    i += 1

// Using a variable as the receiver of a call does not store it
def consumeAndUse(n: Int): Unit =
  var a: Slice^ = Slice()
  var i = 0
  while i < n do
    a.fill(0)
    send(a)
    a = Slice()
    i += 1


// A method defined in a loop is checked on its own
class Log extends Mutable:
  update def add(s: Slice^): Unit = ()
def methodInLoop(n: Int, log: Log^): Unit =
  var i = 0
  while i < n do
    def f(): Unit =
      var b: Slice^ = Slice()
      log.add(b)
      send(b)
    f()
    i += 1
