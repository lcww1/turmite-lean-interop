import Sweep32.Block34465562
import TurmiteInterop.DoubleLoss

/-! Only a partial interval is needed to read the three incoming
headings and phases. The later return uses the end snapshot directly. -/
namespace AtlasFrontier.SwitchGuard.Loss32
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary.Corner
open NorthwestPair
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def reads (s : State) (i : Nat) : Prop :=
  pos word s i = (-264,543) ∧ dir word s i = .west ∧ old word s i = 2 ∧
  pos word s (i+1) = (-264,542) ∧ dir word s (i+1) = .south ∧ old word s (i+1) = 7 ∧
  pos word s (i+2) = (-265,542) ∧ dir word s (i+2) = .west ∧ old word s (i+2) = 3 ∧
  pos word s (i+3) = (-265,543) ∧ dir word s (i+3) = .north ∧ old word s (i+3) = 0

private def checkReads (a : Snapshot) (n : Nat) : Bool :=
  match MovingReplay.run thin word n a with
  | none => false
  | some b =>
    let s := decode thin b
    decide (pos word s 0 = (-264,543) ∧ dir word s 0 = .west ∧ old word s 0 = 2 ∧
      pos word s 1 = (-264,542) ∧ dir word s 1 = .south ∧ old word s 1 = 7 ∧
      pos word s 2 = (-265,542) ∧ dir word s 2 = .west ∧ old word s 2 = 3 ∧
      pos word s 3 = (-265,543) ∧ dir word s 3 = .north ∧ old word s 3 = 0)

private theorem tested : checkReads at34464768 791 = true := by decide +kernel

private def s := decode thin at34465562
private theorem after :
    ((List.range 17).all fun i => pos word s i != (-264,543)) = true ∧
    pos word s 17 = (-264,543) ∧ dir word s 17 = .east ∧ old word s 17 = 3 :=
  by decide +kernel

private theorem plus (u : State) (t i : Nat) :
    walk word u (t+i) = walk word (walk word u t) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (step word) ih

private theorem zero (u : State) : walk word u 0 = u := rfl

attribute [local irreducible] walk

private theorem sound {t n : Nat} {a : Snapshot}
    (before : walk word blank t = decode thin a)
    (ok : checkReads a n = true) : reads blank (t+n) := by
  unfold checkReads at ok
  cases done : MovingReplay.run thin word n a with
  | none => simp [done] at ok
  | some b =>
    simp only [done,decide_eq_true_eq] at ok
    rw [MovingReplay.run_eq] at done
    have eq : walk word blank (t+n) = decode thin b := by
      rw [plus,before,(run_sound done).destination]
    unfold reads
    simp only [pos,dir,old,plus blank (t+n),eq]
    simp only [pos,dir,old,zero] at ok
    exact ok

theorem trace_of (before : walk word blank 34464768 = decode thin at34464768) :
    reads blank 34465559 := sound before tested

theorem return_of {t : Nat} (done : walk word blank t = decode thin at34465562) :
    (∀ i, t ≤ i → i < t+17 → pos word blank i ≠ (-264,543)) ∧
    pos word blank (t+17) = (-264,543) ∧ dir word blank (t+17) = .east ∧
    old word blank (t+17) = 3 := by
  constructor
  · intro i lo hi
    have no := List.all_eq_true.mp after.1 (i-t) (List.mem_range.mpr (by omega))
    have eq := plus blank t (i-t)
    rw [show t+(i-t)=i by omega,done] at eq
    rw [pos,eq]
    exact bne_iff_ne.mp no
  · rw [pos,dir,old,plus,done]
    exact after.2

end AtlasFrontier.SwitchGuard.Loss32
