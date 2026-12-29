import TurmiteInterop.PatchReplay

/-! Enlarge a 2 × 2 tile frame by one tile to the west and south.
The common tile boundaries preserve the slot within every retained tile. -/
namespace AtlasFrontier.Patch
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

def small (bits : Nat) : Replay.Frame := ⟨-8,-8,32,32,bits⟩
def large (bits : Nat) : Replay.Frame := ⟨-24,-24,48,48,bits⟩

def transferBoard (b : Board) : Board :=
  let lower := (Board.empty.write 4 (b.lookup 0)).write 5 (b.lookup 1)
  (lower.write 7 (b.lookup 2)).write 8 (b.lookup 3)

def transfer (s : Snapshot) : Snapshot := {s with board := transferBoard s.board}

variable {bits : Nat} {z : Cell}

private theorem included (h : (small bits).Inside z) : (large bits).Inside z := by
  simp only [Replay.Frame.Inside,small,large] at *
  omega

private theorem keys (h : (small bits).Inside z) :
    (tile (large bits) z = 4 ∧ tile (small bits) z = 0) ∨
    (tile (large bits) z = 5 ∧ tile (small bits) z = 1) ∨
    (tile (large bits) z = 7 ∧ tile (small bits) z = 2) ∨
    (tile (large bits) z = 8 ∧ tile (small bits) z = 3) := by
  simp only [Replay.Frame.Inside,small,large,tile] at *
  omega

theorem read_transfer (bits : Nat) (b : Board) (z : Cell) :
    read (large bits) (transferBoard b) z = read (small bits) b z := by
  by_cases h : (small bits).Inside z
  · have same : slot (large bits) z = slot (small bits) z := by
      simp only [Replay.Frame.Inside,small,large,slot] at *
      omega
    have eq : (transferBoard b).lookup (tile (large bits) z) = b.lookup (tile (small bits) z) := by
      rcases keys h with p|p|p|p <;> simp [p.1,p.2,transferBoard,Board.lookup_write]
    rw [SparseReplay.read,ite_eq_left (included h),SparseReplay.read,ite_eq_left h,same,eq]
    rfl
  · by_cases g : (large bits).Inside z
    · have outside : tile (large bits) z ≠ 4 ∧ tile (large bits) z ≠ 5 ∧
          tile (large bits) z ≠ 7 ∧ tile (large bits) z ≠ 8 := by
        simp only [Replay.Frame.Inside,small,large,tile] at *
        omega
      obtain ⟨a,c,d,e⟩ := outside
      simp [SparseReplay.read,h,g,transferBoard,Board.lookup_write,a,c,d,e,Replay.Frame.digit]
    · simp [SparseReplay.read,h,g]

theorem decode_transfer (bits : Nat) (s : Snapshot) :
    decode (large bits) (transfer s) = decode (small bits) s := by
  unfold SparseReplay.decode transfer
  congr 1
  exact funext (read_transfer bits s.board)

/-- Reuse the exact prefix, including every earlier departure bound. -/
theorem lift_segment {w : Word} {s : Snapshot} {n : Nat}
    (early : Segment (small bits) w initial s n) :
    Segment (large bits) w initial (transfer s) n := by
  constructor
  · rw [start,decode_transfer]
    exact early.from_blank.1
  · rw [start]
    exact fun i hi => included (early.from_blank.2 i hi)

end AtlasFrontier.Patch
