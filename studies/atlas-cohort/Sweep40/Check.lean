import Sweep40.Table
import SwitchGuard.Narrow
import TurmiteInterop.CornerRay

/-! A common four-step approach, two outcomes. The local read at E
predicts the outcome in this table. The proof checks the global condition
separately, using the exact history of A or an explicit earlier hit on F. -/
namespace AtlasFrontier.SwitchGuard.Loss40
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteInterop.Itinerary.Corner Events
set_option autoImplicit false

/-- From the landing D, rotate the final step clockwise by a quarter turn. -/
def side (r : Loss) : Cell := (r.landing.2-r.site.2,r.site.1-r.landing.1)
def A (r : Loss) : Cell := shift (side r) r.landing
def B (r : Loss) : Cell := shift (side r) r.site
def E (r : Loss) : Cell := shift (side r) (A r)
def F (r : Loss) : Cell := shift (r.landing.1-r.site.1,r.landing.2-r.site.2) (A r)
def other (r : Loss) : Loss := { r with site := A r, count := 1 }

def Shape (r : Loss) : Prop :=
  r.source = r.site ∧ r.count = 3 ∧
  Flank r.east r.north r.site r.landing (A r) ∧
  OnRay r.east r.north r.site r.landing (A r) (F r) ∧
  (lag r = 0 ∨ lag r = 6 ∨ lag r = 14)

instance (r : Loss) : Decidable (Shape r) := by unfold Shape; infer_instance

def Approach (r : Loss) (s : State) (i : Nat) : Prop :=
  pos word s (i+10) = E r ∧ old word s (i+10) = (if pair r then 0 else 3) ∧
  pos word s (i+11) = A r ∧ old word s (i+11) = 0 ∧
  pos word s (i+12) = B r ∧ old word s (i+12) = 3 ∧
  pos word s (i+13) = r.site ∧ old word s (i+13) = 3 ∧
  (pair r = false → pos word s (i+(14-lag r)) = F r)

instance (r : Loss) (s : State) (i : Nat) : Decidable (Approach r s i) := by
  unfold Approach
  infer_instance

def readTest (r : Loss) (a : Snapshot) (n : Nat) : Bool :=
  match MovingReplay.run thin word n a with
  | none => false
  | some b => decide (Approach r (decode thin b) 0)

def test (r : Loss) (a : Snapshot) (n : Nat) : Bool :=
  decide (Shape r) && readTest r a n && r.test thin word a (n+13) &&
    (!pair r || (other r).test thin word a (n+13))

private theorem splitWalk (s : State) (t i : Nat) :
    walk word s (t+i) = walk word (walk word s t) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step word) ih

attribute [local irreducible] walk

theorem read_sound {r : Loss} {a : Snapshot} {t n : Nat}
    (before : walk word blank t = decode thin a)
    (ok : readTest r a n = true) : Approach r blank (t+n) := by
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

end AtlasFrontier.SwitchGuard.Loss40
