import Sweep40.Check

/-! Reuse the geometry from the earlier study. A proposed delay table
chooses which tests to run. The evidence for each site checks the actual
trajectory, independently of the origin of the table. -/
namespace AtlasFrontier.SwitchGuard.PanelTest
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner Events
open Loss40 (A B E F other)
set_option autoImplicit false

variable (lag : Loss → Nat)
def paired (r : Loss) := lag r == 0

def Shape (r : Loss) : Prop :=
  r.source = r.site ∧ r.count = 3 ∧
  Flank r.east r.north r.site r.landing (A r) ∧
  OnRay r.east r.north r.site r.landing (A r) (F r) ∧
  (lag r = 0 ∨ lag r = 6 ∨ lag r = 14)

instance (r : Loss) : Decidable (Shape lag r) := by unfold Shape; infer_instance

def Approach (r : Loss) (s : State) (i : Nat) : Prop :=
  pos word s (i+10) = E r ∧ old word s (i+10) = (if paired lag r then 0 else 3) ∧
  pos word s (i+11) = A r ∧ old word s (i+11) = 0 ∧
  pos word s (i+12) = B r ∧ old word s (i+12) = 3 ∧
  pos word s (i+13) = r.site ∧ old word s (i+13) = 3 ∧
  (paired lag r = false → pos word s (i+(14-lag r)) = F r)

instance (r : Loss) (s : State) (i : Nat) : Decidable (Approach lag r s i) := by
  unfold Approach
  infer_instance

def readTest (r : Loss) (a : Snapshot) (n : Nat) : Bool :=
  match MovingReplay.run thin word n a with
  | none => false
  | some b => decide (Approach lag r (decode thin b) 0)

def test (r : Loss) (a : Snapshot) (n : Nat) : Bool :=
  decide (Shape lag r) && readTest lag r a n && r.test thin word a (n+13) &&
    (!paired lag r || (other r).test thin word a (n+13))

private theorem splitWalk (s : State) (t i : Nat) :
    walk word s (t+i) = walk word (walk word s t) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step word) ih

attribute [local irreducible] walk

theorem read_sound {r : Loss} {a : Snapshot} {t n : Nat}
    (before : walk word blank t = decode thin a)
    (ok : readTest lag r a n = true) : Approach lag r blank (t+n) := by
  unfold readTest at ok
  cases done : MovingReplay.run thin word n a with
  | none => simp [done] at ok
  | some b =>
    simp only [done,decide_eq_true_eq] at ok
    rw [MovingReplay.run_eq] at done
    have eq : walk word blank (t+n) = decode thin b := by
      rw [splitWalk,before,(run_sound done).destination]
    unfold Approach at *
    simp only [pos,old,splitWalk blank (t+n),eq]
    simpa only [pos,old,Nat.zero_add] using ok

end AtlasFrontier.SwitchGuard.PanelTest
