import Frontier.Classification
import Cohort.Primitive

/-! A checked frontier record. Its type enforces the literal word, drift,
period, minimum visit count and classification of the supplied cycle.
The clock specifies when to ask for entrance on the original blank orbit. -/
namespace AtlasFrontier
open TurmiteLean.Highways.Frontier TurmiteInterop
set_option autoImplicit false

structure Record where
  band : Zone
  start : Packed
  finish : Packed
  clock : Nat
  period : Nat
  minimum : Nat
  flex : Bool
  proof : Evidence band start finish period minimum flex

def record {b : Zone} {a z : Packed} {p m : Nat} {f : Bool}
    (T : Nat) (e : Evidence b a z p m f) : Record := ⟨b,a,z,T,p,m,f,e⟩

namespace Record
variable (r : Record)

def spelling := r.band.word.turns
def primitive := AtlasCohort.primitive r.spelling
def Hit := r.band.Entry r.start (TurmiteLean.Highways.orbit r.band.word r.clock)

theorem panel : Classified r.band (PowerTransfer.state (r.band.expand r.start))
    0 r.period r.minimum r.flex := r.proof.prepared

theorem from_blank (h : r.Hit) : Classified r.band blank r.clock r.period r.minimum r.flex :=
  r.proof.blank h

end Record
end AtlasFrontier
