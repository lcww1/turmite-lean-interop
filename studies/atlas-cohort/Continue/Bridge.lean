import TurmiteInterop.SparseReplay

/-! Transport a checked segment into a larger, tile-aligned frame.
The checker compares every target tile against its original packed
value or zero in the new margin. It places no condition on unused
trie keys, which contribute nothing to the decoded lattice. -/
namespace AtlasFrontier.Continue
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- All dimensions and margins count 16 × 16 tiles. The original
southwest corner is given in physical cell coordinates. -/
structure Padding where
  west : Int
  south : Int
  cols : Nat
  rows : Nat
  left : Nat
  right : Nat
  below : Nat
  above : Nat
  bits : Nat

namespace Padding
variable (p : Padding)

def width := p.left + p.cols + p.right
def height := p.below + p.rows + p.above

def source : Replay.Frame :=
  ⟨p.west, p.south, 16*p.cols, 16*p.rows, p.bits⟩

def target : Replay.Frame :=
  ⟨p.west - 16*p.left, p.south - 16*p.below, 16*p.width, 16*p.height, p.bits⟩

def inSource (i j : Nat) : Prop :=
  p.left ≤ i ∧ i < p.left + p.cols ∧ p.below ≤ j ∧ j < p.below + p.rows

instance (i j : Nat) : Decidable (p.inSource i j) := by unfold inSource; infer_instance

def expected (old : Board) (i j : Nat) : Nat :=
  if p.inSource i j then old.lookup ((i-p.left) + p.cols*(j-p.below)) else 0

def check (a b : Snapshot) : Bool :=
  decide (a.cell = b.cell ∧ a.heading = b.heading) &&
  (List.range p.width).all fun i =>
    (List.range p.height).all fun j =>
      decide (b.board.lookup (i + p.width*j) = p.expected a.board i j)

variable {p} {a b : Snapshot} {z : Cell}

theorem included (h : p.source.Inside z) : p.target.Inside z := by
  simp only [Replay.Frame.Inside, source, target, width, height] at *
  omega

theorem read_eq (ok : p.check a b = true) (z : Cell) :
    read p.target b.board z = read p.source a.board z := by
  by_cases h : p.target.Inside z
  · let i := (z.1-p.target.west).toNat / 16
    let j := (z.2-p.target.south).toNat / 16
    have hi : i < p.width := by
      simp only [i,Replay.Frame.Inside,target] at *
      omega
    have hj : j < p.height := by
      simp only [j,Replay.Frame.Inside,target] at *
      omega
    have key : tile p.target z = i + p.width*j := by
      simp only [tile, i, j, target, show (16*p.width+15)/16 = p.width by omega]
    have same := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
    have value := of_decide_eq_true (List.all_eq_true.mp same j (List.mem_range.mpr hj))
    have region : p.inSource i j ↔ p.source.Inside z := by
      simp only [i,j,inSource,Replay.Frame.Inside,source,target] at *
      omega
    rw [SparseReplay.read,ite_eq_left h,key,value,expected,SparseReplay.read]
    by_cases old : p.source.Inside z
    · have original : tile p.source z = i-p.left + p.cols*(j-p.below) := by
        simp only [tile, source, show (16*p.cols+15)/16 = p.cols by omega]
        have x : (z.1-p.west).toNat / 16 = i-p.left := by
          simp only [i,target,source,Replay.Frame.Inside] at *
          omega
        have y : (z.2-p.south).toNat / 16 = j-p.below := by
          simp only [j,target,source,Replay.Frame.Inside] at *
          omega
        rw [x,y]
      have sameSlot : slot p.target z = slot p.source z := by
        simp only [slot,source,target,Replay.Frame.Inside] at *
        omega
      rw [ite_eq_left (region.mpr old),ite_eq_left old,original,sameSlot]
      rfl
    · simp [region,old,Replay.Frame.digit]
  · have outside : ¬ p.source.Inside z := fun old => h (included old)
    simp [SparseReplay.read,h,outside]

theorem decode_eq (ok : p.check a b = true) : decode p.target b = decode p.source a := by
  obtain ⟨cell,heading⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  unfold SparseReplay.decode
  rw [cell,heading,funext (read_eq ok)]

/-- A successful finite comparison transports the mathematical endpoint
and the bound on every earlier departure. The prefix proof is reused. -/
theorem lift_segment {w : Word} {n : Nat} (early : Segment p.source w initial a n)
    (ok : p.check a b = true) : Segment p.target w initial b n := by
  constructor
  · rw [start,decode_eq ok]
    exact early.from_blank.1
  · rw [start]
    exact fun i hi => included (early.from_blank.2 i hi)

end Padding
end AtlasFrontier.Continue
