import Frontier876.Reads
import Tests.IntervalReplay
/-! Positive examples for both kinds of hit. The final test checks why
the accounting pass needs distinct entries in each visit table. -/
namespace AtlasFrontier.IntervalTests
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
open TurmiteInterop.Tests.Interval AtlasFrontier.Short.Through876

theorem good : IntervalReplay.check grid rule initial 256 finish parts = true := by decide +kernel
theorem start_at_zero : walk rule blank 0 = SparseReplay.decode grid initial := (start grid).symm

theorem seedEvent : Event rule blank 55 (.seed block) := by
  exact event_of_cut (i := 55) start_at_zero good ⟨parts.take 7,parts.drop 8,rfl,rfl⟩

theorem hitEvent : Event rule blank 81 (.exactHit (-1,-1) block) := by
  exact event_of_cut (i := 81) start_at_zero good ⟨parts.take 9,parts.drop 10,rfl,rfl⟩

theorem turnSeedEvent : Event rule blank 1 (.turnSeed turn) := by
  exact event_of_cut (i := 1) start_at_zero good ⟨parts.take 1,parts.drop 2,rfl,rfl⟩

theorem turnHitEvent : Event rule blank 15 (.turnHit (1,1) turn) := by
  exact event_of_cut (i := 15) start_at_zero good ⟨parts.take 3,parts.drop 4,rfl,rfl⟩

example (k : Nat) (le : k ≤ 8) :
    pos rule blank (81+k) = shift (-1,-1) (pos rule blank (55+k)) ∧
    dir rule blank (81+k) = dir rule blank (55+k) :=
  observed_exact seedEvent hitEvent le

example (k : Nat) (lt : k < 8) : old rule blank (81+k) = old rule blank (55+k) :=
  observed_read seedEvent hitEvent lt

example (k : Nat) (le : k ≤ 8) :
    pos rule blank (15+k) = shift (1,1) (pos rule blank (1+k)) ∧
    dir rule blank (15+k) = dir rule blank (1+k) :=
  observed_turn turnSeedEvent turnHitEvent le

example (k : Nat) (lt : k < 8) : letter rule (old rule blank (15+k)) = letter rule (old rule blank (1+k)) :=
  observed_instruction turnSeedEvent turnHitEvent lt

theorem verified : Reads.check grid rule initial 256 finish parts [2,4] = true := by decide +kernel
example : Reads.check grid rule initial 256 finish parts [4,2] = false := by decide +kernel
example : Reads.check grid rule initial 256 finish parts [2,4,0] = false := by decide +kernel
example : Reads.check grid rule initial 256 finish parts [2] = false := by decide +kernel
example : Reads.unequal rule (walk rule blank 1) (walk rule blank 15) 8 = 2 :=
  Reads.paired (left := parts.take 3) (right := parts.drop 4)
    start_at_zero verified rfl turnSeedEvent rfl
example : Reads.unequal rule (walk rule blank 1) (walk rule blank 29) 8 = 4 :=
  Reads.paired (left := parts.take 5) (right := parts.drop 6)
    start_at_zero verified rfl turnSeedEvent rfl

theorem dupe : TurnReplay.Certificate rule
    (SparseReplay.decode tileA startA) (SparseReplay.decode tileA endA)
    8 (((-1,0),2) :: visits) := TurnReplay.source (by decide +kernel)

def changed : List (Part rule) := parts.take 3 ++ .turnHit (1,1) dupe :: parts.drop 4
example : IntervalReplay.check grid rule initial 256 finish changed = true := by decide +kernel
example : ∀ ds, Reads.check grid rule initial 256 finish changed ds = false := by
  intro ds
  cases ds with
  | nil => decide +kernel
  | cons d tail => rfl

end AtlasFrontier.IntervalTests
