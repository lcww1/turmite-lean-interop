import GainThirtyTwo.Mask

/-! The earlier ninety-bit mask can be used without modification in
any three-bit frame that puts the thirty-seven probes in a single tile.
Shift the tile once, using the physical lower-left probe as the anchor. -/
namespace AtlasFrontier.GainForty.Relocate
open TurmiteInterop TurmiteInterop.SparseReplay GainTwentyFour GainTwentyFour.Columns
open GainThirtyTwo
open GainThirtyTwo.Projection (Single aligned alignment)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def corner : Cell := (-175,90)

def chunk (f : Replay.Frame) (a : Snapshot) :=
  a.board.lookup (tile f corner) >>> (3 * slot f corner)

variable {f : Replay.Frame}

theorem address (one : Single f) {z : Cell} (hz : z ∈ tests) :
    f.Inside z ∧ tile f z = tile f corner ∧ slot f z = slot f corner + slot aligned z := by
  obtain ⟨lo,hi,x,y⟩ := (alignment f).mp one
  obtain ⟨k,h⟩ := one
  have bounds : (tests.all fun u => decide (-175 ≤ u.1 ∧ u.1 ≤ -168 ∧ 90 ≤ u.2 ∧ u.2 ≤ 99)) =
      true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp bounds z hz)
  refine ⟨(h z hz).1,(h z hz).2.trans (h corner (by decide +kernel)).2.symm,?_⟩
  simp only [Replay.Frame.Inside,slot,corner,aligned,Projection.frame] at lo hi ⊢
  omega

theorem read_chunk (one : Single f) (width : f.bits = 3) (a : Snapshot) {z : Cell}
    (hz : z ∈ tests) : aligned.digit (chunk f a) (slot aligned z) = read f a.board z := by
  obtain ⟨inside,key,index⟩ := address one hz
  rw [SparseReplay.read,ite_eq_left inside,key,index]
  simp only [Replay.Frame.digit,chunk,width,show aligned.bits = 3 by rfl,
    Nat.mul_add,Nat.shiftRight_add]

/-- The strict reading includes all 111 bits. It works even on a tile
that uses the invalid phase seven. -/
theorem full_word (one : Single f) (width : f.bits = 3) (a : Snapshot) :
    Projection.oneWord (chunk f a) = Projection.stamp (decode f a) :=
  Projection.pack_eq (fun _ hz => read_chunk one width a hz)

/-- Reuse the old mask. No claim about a particular endpoint or about
the validity of the untested digits is needed here. -/
theorem masked (one : Single f) (width : f.bits = 3) (a : Snapshot) :
    chunk f a &&& Bits.mask = Bits.template ↔ Bits.Matches (decode f a) := by
  let b : Snapshot := { a with board := Board.empty.write 451 (chunk f a) }
  have key : b.board.lookup 451 = chunk f a := by simp [b,Board.lookup_write]
  have same {z : Cell} (hz : z ∈ tests) :
      (decode aligned b).symbols z = (decode f a).symbols z := by
    have ok : (tests.all fun u => decide (aligned.Inside u ∧ tile aligned u = 451)) =
        true := by decide +kernel
    obtain ⟨inside,id⟩ := of_decide_eq_true (List.all_eq_true.mp ok z hz)
    change read aligned b.board z = read f a.board z
    rw [SparseReplay.read,ite_eq_left inside,id,key,read_chunk one width a hz]
  rw [← key,Bits.exact_mask]
  constructor
  · intro ok z hz
    rw [← same hz]
    exact ok z hz
  intro ok z hz
  rw [same hz]
  exact ok z hz

def check (f : Replay.Frame) (a : Snapshot) :=
  decide (Probe.pose (decode f a) = top) && decide (chunk f a &&& Bits.mask = Bits.template)

theorem check_iff (one : Single f) (width : f.bits = 3) (a : Snapshot)
    (v : Valid w (decode f a)) :
    check f a = true ↔ (Projection.view (decode f a)).accepts = true := by
  have lt (z : Cell) : (decode f a).symbols z < 8 := Nat.lt_trans (v z) (by decide)
  simp only [check,Projection.Reading.accepts,Bool.and_eq_true,decide_eq_true_eq,
    masked one width,Bits.local_iff v]
  exact and_congr Iff.rfl (Projection.accepted_iff lt).symm

def fast (f : Replay.Frame) (a : Snapshot) (n : Nat) : Bool :=
  match GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a) with
  | some b => check f b
  | none => false

theorem fast_iff (one : Single f) (width : f.bits = 3) (a : Snapshot) (n : Nat)
    (v : Valid w (decode f a)) :
    fast f a n = true ↔ ∃ r, Projection.capture f a n = some r ∧ r.accepts = true := by
  unfold fast Projection.capture
  cases h : GuardedReplay.loop allow f w n (MovingReplay.Cursor.start a) with
  | none => simp
  | some b =>
    have good : GuardedReplay.Guarded allow f w a b n := GuardedReplay.sound h
    have valid := valid_walk v n
    rw [good.segment.destination] at valid
    simp only [check_iff one width b valid,Option.map_some,Function.comp_apply,Option.some.injEq,
      exists_eq_left']

end AtlasFrontier.GainForty.Relocate
