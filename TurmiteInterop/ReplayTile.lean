module

public import TurmiteInterop.SparseReplay

/-!
# Reuse a dense 16 × 16 prefix in a larger tiled frame

The anchor of the small frame must be a tile corner. Copying one packed
natural number preserves the entire mathematical state, so subsequent
segments may use the larger frame without replaying the prefix.
-/
@[expose] public section
namespace TurmiteInterop.SparseReplay
set_option autoImplicit false

/-- Extend a dense tile by whole tiles on each side. -/
def widen (f : Replay.Frame) (left right below above : Nat) : Replay.Frame :=
  ⟨f.west - 16*left, f.south - 16*below,
   16*(left+1+right), 16*(below+1+above), f.bits⟩

/-- Place the packed board in the tile at column i, row j.
The number of extra rows above does not affect the key. -/
def liftTile (i right j : Nat) (a : Replay.Snapshot) : Snapshot :=
  ⟨a.cell, a.heading, Board.empty.write (i + (i+1+right)*j) a.board⟩

variable {f : Replay.Frame} (i right j above : Nat)

private theorem included (hw : f.width = 16) (hh : f.height = 16) {z : Cell}
    (inside : f.Inside z) : (widen f i right j above).Inside z := by
  simp only [Replay.Frame.Inside, widen] at *
  omega

private theorem location (hw : f.width = 16) (hh : f.height = 16) {z : Cell}
    (hz : (widen f i right j above).Inside z) :
    tile (widen f i right j above) z = i + (i+1+right)*j ↔ f.Inside z := by
  simp only [Replay.Frame.Inside,widen] at hz
  unfold tile Replay.Frame.Inside
  simp only [widen, show (16*(i+1+right)+15)/16 = i+1+right by omega]
  constructor
  · intro key
    have left : (z.1-(f.west-16*i)).toNat / 16 < i+1+right := by omega
    have hi : i < i+1+right := by omega
    have dx := congrArg (fun a : Nat => a % (i+1+right)) key
    have dy := congrArg (fun a : Nat => a / (i+1+right)) key
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt hi] at dx
    have pos : 0 < i+1+right := by omega
    simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt left,Nat.div_eq_of_lt hi] at dy
    omega
  · intro h
    rw [show (z.1-(f.west-16*i)).toNat / 16 = i by omega,
        show (z.2-(f.south-16*j)).toNat / 16 = j by omega]

/-- All 256 phase slots agree. Every other cell still reads zero. -/
theorem decode_liftTile (hw : f.width = 16) (hh : f.height = 16) (a : Replay.Snapshot) :
    decode (widen f i right j above) (liftTile i right j a) = f.decode a := by
  unfold decode Replay.Frame.decode
  congr 1
  funext z
  by_cases hz : (widen f i right j above).Inside z
  · rw [read,ite_eq_left hz,Replay.Frame.read]
    simp only [liftTile,Board.lookup_write,location i right j above hw hh hz,
      Board.lookup_empty]
    by_cases inTile : f.Inside z
    · have eq : slot (widen f i right j above) z = f.slot z := by
        simp only [Replay.Frame.Inside] at inTile
        simp only [slot,widen,Replay.Frame.slot,hw]
        omega
      rw [ite_eq_left inTile,ite_eq_left inTile,eq]
      rfl
    · simp [inTile,Replay.Frame.digit]
  · have out : ¬ f.Inside z := fun h => hz (included i right j above hw hh h)
    simp [read,hz,Replay.Frame.read,out]

/-- A verified dense prefix is already a verified sparse prefix. -/
theorem of_tile {w : Word} {b : Replay.Snapshot} {n : Nat}
    (hw : f.width = 16) (hh : f.height = 16)
    (prefixProof : f.Segment w Replay.initial b n) :
    Segment (widen f i right j above) w initial (liftTile i right j b) n := by
  constructor
  · rw [start,decode_liftTile i right j above hw hh]
    exact prefixProof.from_blank.1
  · rw [start]
    exact fun k hk => included i right j above hw hh (prefixProof.from_blank.2 k hk)

end TurmiteInterop.SparseReplay
