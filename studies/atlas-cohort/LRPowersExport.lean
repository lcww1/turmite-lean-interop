import LRPowers.Reads

namespace AtlasFrontier.LRPowers
open TurmiteLean.Highways.Frontier TurmiteInterop.Itinerary
set_option autoImplicit false

structure Record where
  b : Zone
  lag : Nat
  visits : Nat
  alt : Nat
  obs : Nat
  literal : AtlasCohort.primitive b.word.turns = false
  proved : Classified b TurmiteInterop.blank obs lag visits true
  offset : alt < (ant b).turns.length ∧ Agrees (ant b) visits alt ∧
    ∀ i, 0 < i → i < alt → ¬ Agrees (ant b) visits i
  clockExact : ∀ S, Translation.Events b.word b.drift lag S ↔ obs ≤ S

def row (k : Nat) (h : 2 ≤ k) : Record := by
  have hk : 0 < k := by omega
  obtain ⟨len,pass,miss⟩ := alternative hk h
  refine ⟨band k hk,104,1,2,10077,imprimitive hk h,classified hk h,⟨len,pass,?_⟩,?_⟩
  · intro i lo hi;rw [show i=1 by omega];exact miss
  intro S
  have ok : Allowed 104 drift 104 drift := ⟨1,by decide,rfl,by decide⟩
  exact (observations hk (S := S) (v := drift) (by decide : 0 < 104)).trans
    (by rw [clock,ite_eq_right (show k≠1 by omega),and_iff_left ok])

def samples := [row 2 (by decide),row 3 (by decide),row 4 (by decide),row 5 (by decide),
    row 6 (by decide)]

def emit : IO Unit := do
  IO.println "rule,trace,primitive,period,dx,dy,min_visits,alternative,outcome,clock"
  for r in samples do
    let w := String.ofList (r.b.word.turns.map fun x => if x = .left then 'L' else 'R')
    let d := r.b.drift
    IO.println s!"{w},{w},0,{r.lag},{d.1},{d.2},{r.visits},{r.alt},flexible,{r.obs}"

end AtlasFrontier.LRPowers

def main : IO Unit := AtlasFrontier.LRPowers.emit
