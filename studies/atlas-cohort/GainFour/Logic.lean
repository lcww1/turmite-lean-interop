import Octa.Repack
import Continue.Bridge

/-! Moving a residual equality to a later verified checkpoint preserves
its strength even when the two checkpoints use different encodings. -/
namespace AtlasFrontier.GainFour
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

variable {f g : Replay.Frame} {a : Snapshot} {w : Word} {m n : Nat}

/-- A verified continuation shortens a residual walk by exactly its length.
The destination can be any mathematical state. -/
theorem residual_iff {u v : State} (early : walk w blank m = u)
    (later : walk w blank (m+n) = v) (goal : State) (r : Nat) :
    walk w u (n+r) = goal ↔ walk w v r = goal := by
  have join (i k : Nat) : walk w blank (i+k) = walk w (walk w blank i) k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (step w) ih
  rw [← early,← later,← join,← join,Nat.add_assoc]

/-- Exactly the first n departures must fit. The landing at n is free. -/
def Fits (w : Word) (f : Replay.Frame) (n : Nat) :=
  ∀ t, t < n → f.Inside (pos w blank t)

theorem covers (seg : Segment f w initial a m) (later : n ≤ m)
    (extendsFrame : Octa.Repack.contains g f) : Fits w g n := by
  intro t ht
  have inside := seg.from_blank.2 t (Nat.lt_of_lt_of_le ht later)
  unfold Octa.Repack.contains at extendsFrame
  unfold Replay.Frame.Inside at *
  omega

theorem landing {t : Nat} {z : Cell} (atCell : pos w blank t = z) (fits : Fits w f n)
    (lt : t < n) : f.Inside z := atCell ▸ fits t lt

/-- Four occupied sites can force every exact sparse encoding to contain
a given rectangle, independently of its origin or bit width. -/
structure Limits (s : State) (box : Replay.Frame) : Prop where
  west : ∃ y, s.symbols (box.west,y) ≠ 0
  east : ∃ y, s.symbols (box.west+box.width-1,y) ≠ 0
  south : ∃ x, s.symbols (x,box.south) ≠ 0
  north : ∃ x, s.symbols (x,box.south+box.height-1) ≠ 0

theorem Limits.contained {s : State} (lim : Limits s f) (eq : s = decode g a) :
    Octa.Repack.contains g f := by
  have active (z : Cell) (nz : s.symbols z ≠ 0) : g.Inside z := by
    by_cases inside : g.Inside z
    · exact inside
    · rw [eq] at nz
      exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,inside]))
  obtain ⟨⟨_,l⟩,⟨_,r⟩,⟨_,b⟩,⟨_,t⟩⟩ := lim
  have west := (active _ l).1
  have east := (active _ r).2.1
  have south := (active _ b).2.2.1
  have north := (active _ t).2.2.2
  simp only [Octa.Repack.contains] at *
  omega

end AtlasFrontier.GainFour
