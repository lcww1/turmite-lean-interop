import Short62.Diagnostics

/-! Literal words, clocks and counts are read from records carrying proofs. -/
namespace AtlasFrontier.Short62
set_option autoImplicit false

def immediate (r : Record) := r.c.delay == 0
def distinct (r : Record) := r.c.pos+1 < r.c.obs && !immediate r
def atCap (r : Record) := r.c.boxes == r.c.cap
def beyond (r : Record) := decide (r.c.lag < r.c.delay)
def waiting (r : Record) := decide (r.c.pos+1 < r.c.obs)
def extra (r : Record) := !r.contains && !immediate r

structure Counts where
  words : Nat
  moves : Nat
  departures : Nat
  boxes : Nat
  bound : Nat
  delayedReads : Nat
  instant : Nat
  fourTimes : Nat
  sharp : Nat
  longWait : Nat
  deriving DecidableEq, Repr

def count (rs : List Record) : Counts where
  words := rs.length
  moves := (rs.map fun r => r.c.obs+r.c.lag).sum
  departures := (rs.map fun r => r.c.lag).sum
  boxes := (rs.map fun r => r.c.boxes).sum
  bound := (rs.map fun r => r.c.cap).sum
  delayedReads := rs.countP waiting
  instant := rs.countP immediate
  fourTimes := rs.countP distinct
  sharp := rs.countP atCap
  longWait := rs.countP beyond

def uniqueWords (rs : List Record) := (rs.map fun r => r.c.spelling).Nodup
instance (rs : List Record) : Decidable (uniqueWords rs) := by
  unfold uniqueWords
  infer_instance

end AtlasFrontier.Short62
