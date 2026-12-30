import GainTwentyFour.Probe
import GainSixteen.OneCell

/-! A west-facing ant can move six rows down in twelve moves along
several routes. Four observed sites distinguish the route needed here. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open Probe LastFailure.LLRRLLR GainSixteen
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

abbrev w := ant band
def top : Pose := ⟨(-169,100),.west⟩
def bottom : Pose := ⟨(-169,94),.west⟩
def taps : List Cell := [(-169,98),(-169,96),(-170,99),(-170,97)]
def beginView : Display := ⟨top,taps.map (·,0)⟩
def endView : Display := ⟨bottom,[((-169,98),1),((-169,96),1),((-170,99),0),((-170,97),0)]⟩
def descent : List Rotor := [.left,.left,.right,.right,.left,.left,.right,.right,
                             .left,.left,.right,.right]

/-- Ignoring the rule, the endpoint poses alone admit ten possible routes. -/
theorem ten : (paths 7 ⟨bottom,[]⟩ 12 ⟨top,[]⟩).length = 10 := by decide +kernel

/-- Tracking just four phases leaves one route. -/
theorem unique : paths 7 endView 12 beginView = [descent] := by decide +kernel

theorem forced {s : State} (a : showAt taps s = beginView)
    (b : showAt taps (walk w s 12) = endView) : turns w s 12 = descent := by
  have h := retained w taps s 12
  rw [a,b,show w.turns.length = 7 by decide,unique,List.mem_singleton] at h
  exact h

theorem once : (sites top descent).Nodup := by decide +kernel

def stripe : List Cell := [(-168,99),(-168,98),(-168,97),(-168,96),(-168,95),(-168,94)]
def right (q : Nat) := q = 2 ∨ q = 3 ∨ q = 6
instance (q : Nat) : Decidable (right q) := by unfold right; infer_instance

theorem right_iff (q : Nat) (valid : q < w.turns.length) :
    letter w q = .right ↔ right q := by
  change q < 7 at valid
  have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def Right (s : State) := ∀ z ∈ stripe, right (s.symbols z)

theorem turns_test {s : State} (valid : Valid w s) (atTop : pose s = top)
    (clear : ∀ y, 95 ≤ y → y ≤ 100 → s.symbols (-169,y) = 0) :
    turns w s 12 = descent ↔ Right s := by
  have path := turns_iff w s descent (by rw [atTop]; exact once)
  rw [atTop] at path
  refine path.trans ?_
  have right_sites : (script top descent).filterMap
      (fun e => if e.2 = .right then some e.1 else none) = stripe := by decide +kernel
  have left_sites : ((script top descent).all fun e =>
      decide (e.2 = .left → e.1.1 = -169 ∧ 95 ≤ e.1.2 ∧ e.1.2 ≤ 100)) = true := by decide +kernel
  constructor
  · intro h z hz
    rw [← right_sites,List.mem_filterMap] at hz
    obtain ⟨e,mem,atZ⟩ := hz
    split at atZ
    · have eq := Option.some.inj atZ
      subst z
      exact (right_iff _ (valid _)).mp ((h e mem).trans (by assumption))
    contradiction
  · intro h e he
    rcases e with ⟨⟨x,y⟩,d⟩
    cases d with
    | left =>
      obtain ⟨rfl,lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp left_sites _ he) rfl
      change letter w (s.symbols (-169,y)) = .left
      rw [clear y lo hi]
      decide +kernel
    | right =>
      apply (right_iff _ (valid _)).mpr
      apply h
      rw [← right_sites,List.mem_filterMap]
      exact ⟨_,he,rfl⟩

end AtlasFrontier.GainTwentyFour.Columns
