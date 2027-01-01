import Short2500Wide.LLRLRRLLRLLLLLL
import Short2500Wide.LRLRLRLRRRRRLLL

/-! Two further blank-board entries, in order of total replay length.
Both exhaust the displacement bound on the number of rectangle runs. -/
namespace AtlasFrontier.Short2500Wide
open Short16 (Entry count unique)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

/-- The four earliest starts, allowing arbitrary positive lags. -/
def Four (w : Word) (A H T B : Nat) : Prop :=
  ∀ S, ((∃ q v, 0 < q ∧ Translation.Positions w v q S) ↔ A ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses w v q S) ↔ H ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔ H ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events w v q S) ↔ T ≤ S) ∧
    ((∃ q v, Good w S q v) ↔ B ≤ S)

theorem clocks (r : Short62.Record) :
    Four r.c.word r.c.pos (r.c.pos+1) r.c.obs r.c.atBox := by
  intro S
  obtain ⟨a,b,c,d,_⟩ := (Short16.liftRecord r).clocks S
  exact ⟨a,b,c,d,r.proof.any_rectangle S⟩

theorem both :
    Four LLRLRRLLRLLLLLL.band.word 1297742 1297743 1299436 1302005 ∧
    Four LRLRLRLRRRRRLLL.band.word 2041978 2041979 2041991 2051395 :=
  ⟨clocks LLRLRRLLRLLLLLL.result,clocks LRLRLRLRRRRRLLL.result⟩

def more : List Entry := [LLRLRRLLRLLLLLL.entry, LRLRLRLRRRRRLLL.entry]

theorem roster : unique more ∧
    count more = ⟨2,4198657,857230,1978,1978,2,0,2,2,0⟩ ∧
    (more.map fun r => r.c.delay).sum = 11973 ∧
    (more.all fun r => decide (2000000 < r.c.obs+r.c.lag ∧ r.c.obs+r.c.lag ≤ 2200000 ∧
      r.c.pos+1 < r.c.obs ∧ 0 < r.c.delay ∧ r.c.boxes = r.c.cap)) = true :=
  by decide +kernel

/-- Each true sliding hull can be used. The comparison at the final
wrap and every simultaneous pair of edge changes contribute zero. -/
theorem saturated (r : Entry) (mem : r ∈ more) {f} (h : r.Windows f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = 0 ∧ doubles r.c.word r.c.obs r.c.lag f r.c.lag = 0 := by
  have cap := (of_decide_eq_true (List.all_eq_true.mp roster.2.2.2 r mem)).2.2.2.2
  have := r.accounting h
  omega

end AtlasFrontier.Short2500Wide
