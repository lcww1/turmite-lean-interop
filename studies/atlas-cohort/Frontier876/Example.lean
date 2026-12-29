import Frontier876.Log01

/-! Two copies of one 16-move computation, with all reads different
but every pose and instruction matching. All three operations are
strictly within or touch the same two checkpoint boundaries. -/
namespace AtlasFrontier.Short.Through876
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.IntervalReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem bounded (w : Word) (x y : State) (n : Nat) :
    Reads.unequal w x y n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [Reads.unequal]; split <;> omega

theorem all_different {w : Word} {x y : State} {n : Nat}
    (h : Reads.unequal w x y n = n) {k : Nat} (hk : k < n) :
    old w x k ≠ old w y k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have le := bounded w x y n
    rw [Reads.unequal] at h
    split at h
    · omega
    · by_cases h' : k = n
      · subst k; assumption
      · exact ih (by omega) (by omega)

theorem Translation.separated {w : Word} (r : Translation w)
    (all : r.different = 16) (k : Nat) (hk : k < 16) :
    old w blank (r.earlier+k) ≠ old w blank (r.later+k) := by
  have tail (t : Nat) : walk w blank (t+k) = walk w (walk w blank t) k := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (step w) ih
  unfold old
  rw [tail,tail r.later]
  exact all_different (r.count.trans all) hk

namespace Example
open RunLLLLLLLLLLLLRLRR TurmiteLean.Highways.Frontier.LLLLLLLLLLLLRLRR

def first := link event336 reached256 counts256 (0,2) 8 448 16 rfl rfl rfl (by decide) (by decide)
def second := link event336 reached256 counts256 (2,0) 11 496 16 rfl rfl rfl (by decide) (by decide)

def Copy (t : Nat) (v : Cell) : Prop :=
  (∀ i, i ≤ 16 → pos (ant band) blank (t+i) = shift v (pos (ant band) blank (336+i)) ∧
    dir (ant band) blank (t+i) = dir (ant band) blank (336+i)) ∧
  ∀ i, i < 16 → old (ant band) blank (336+i) ≠ old (ant band) blank (t+i) ∧
    letter (ant band) (old (ant band) blank (t+i)) =
    letter (ant band) (old (ant band) blank (336+i))

theorem two_copies : Copy 448 (0,2) ∧ Copy 496 (2,0) :=
  ⟨⟨first.poses,fun i h => ⟨first.separated rfl i h,first.letters i h⟩⟩,
   ⟨second.poses,fun i h => ⟨second.separated rfl i h,second.letters i h⟩⟩⟩

theorem reject_counts :
    Reads.check wide (ant band) at256 256 at512 plan256 [15,16] = false ∧
    Reads.check wide (ant band) at256 256 at512 plan256 [16] = false ∧
    Reads.check wide (ant band) at256 256 at512 plan256 [16,16,0] = false := by decide +kernel

theorem reject_edits :
    IntervalReplay.run wide (ant band) at256 (plan256.take 8 ++ [.exactHit (0,2) src336.base]) = none ∧
    IntervalReplay.run wide (ant band) at256 (plan256.take 8 ++ [.turnHit (1,2) src336]) = none ∧
    IntervalReplay.check wide (ant band) at256 256 {at512 with board := .empty} plan256 = false := by
  decide +kernel

end Example
end AtlasFrontier.Short.Through876
