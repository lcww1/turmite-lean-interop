import GainThirtyTwo.Alignment
import GainThirtyTwo.Bits

/-! A single masked tile comparison implements the 90-bit criterion.
It relies on phase validity. The strict 111-bit variant also rejects
an invalid phase seven among the probes. -/
namespace AtlasFrontier.GainThirtyTwo.Bits
open TurmiteInterop TurmiteInterop.SparseReplay GainTwentyFour GainTwentyFour.Columns
open Projection (aligned)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
set_option maxHeartbeats 24000000
attribute [local irreducible] walk

def mask : Nat :=
  0x40000000000040000000000040000000000040000000000040000000000043ffc00000000fdff80000001dffbf0000001bd7ff0000001bdfff

def template : Nat :=
  0x4000000000004000000000004000000000004000000000004000000000004122400000000e588800000005919100000018d62100000018d821

theorem count : ((List.range 768).filter mask.testBit).length = 90 := by decide +kernel

private theorem active {z : Cell} (mem : z ∈ tests) :
    aligned.Inside z ∧ tile aligned z = 451 ∧
    aligned.digit mask (slot aligned z) = required z ∧
    aligned.digit template (slot aligned z) = expected z := by
  have ok : (tests.all fun y => decide (aligned.Inside y ∧ tile aligned y = 451 ∧
      aligned.digit mask (slot aligned y) = required y ∧
      aligned.digit template (slot aligned y) = expected y)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok z mem)

private theorem covered {j : Nat} (lt : j < 256) :
    (aligned.digit mask j = 0 ∧ aligned.digit template j = 0) ∨
    ∃ z ∈ tests, slot aligned z = j := by
  let cell (i : Nat) : Cell := (((i%16 : Nat) : Int) - 175, ((i/16 : Nat) : Int) + 90)
  have ok : ((List.range 256).all fun i => decide (
      (aligned.digit mask i = 0 ∧ aligned.digit template i = 0) ∨
      (cell i ∈ tests ∧ slot aligned (cell i) = i))) = true := by unfold cell; decide +kernel
  exact Or.imp_right (fun h => ⟨cell j,h⟩)
    (of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr lt)))

private theorem split (a b i : Nat) :
    aligned.digit (a &&& b) i = aligned.digit a i &&& aligned.digit b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Replay.Frame.digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  cases h : decide (j < aligned.bits) <;> simp

private theorem part (a i : Nat) :
    (aligned.digit a (i/3)).testBit (i%3) = a.testBit i := by
  change (((a >>> (3*(i/3))) % 2^3).testBit (i%3)) = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.div_add_mod,
    decide_eq_true (Nat.mod_lt i (by decide)),Bool.true_and]

/-- The comparison ignores padding and all 219 unsampled digits in the tile. -/
theorem exact_mask (a : Snapshot) :
    a.board.lookup 451 &&& mask = template ↔ Matches (decode aligned a) := by
  constructor
  · intro eq z mem
    obtain ⟨inside,key,m,e⟩ := active mem
    change read aligned a.board z &&& _ = _
    rw [SparseReplay.read,ite_eq_left inside,key,← m,← e,← split,eq]
  intro matched
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i/3 < 256
  · have eq : aligned.digit (a.board.lookup 451 &&& mask) (i/3) = aligned.digit template (i/3) := by
      rw [split]
      rcases covered lt with ⟨m,e⟩|⟨z,hz,pos⟩
      · rw [m,e,Nat.and_zero]
      obtain ⟨inside,key,m,e⟩ := active hz
      rw [← pos,m,e]
      have h : read aligned a.board z &&& _ = _ := matched z hz
      rw [SparseReplay.read,ite_eq_left inside,key] at h
      exact h
    rw [← part _ i,← part template i,eq]
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 768 ≤ i)
  rw [Nat.testBit_and,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : mask < 2^768) bound),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : template < 2^768) bound),Bool.and_false]

def check (a : Snapshot) :=
  decide (Probe.pose (decode aligned a) = top) && decide (a.board.lookup 451 &&& mask = template)

theorem check_iff (a : Snapshot) (v : Valid w (decode aligned a)) :
    check a = true ↔ (Projection.view (decode aligned a)).accepts = true := by
  have lt (z : Cell) : (decode aligned a).symbols z < 8 := Nat.lt_trans (v z) (by decide)
  simp only [check,Projection.Reading.accepts,Bool.and_eq_true,decide_eq_true_eq,
    exact_mask,local_iff v]
  exact and_congr Iff.rfl (Projection.accepted_iff lt).symm

def fast (a : Snapshot) (n : Nat) : Bool :=
  match GuardedReplay.loop allow aligned w n (MovingReplay.Cursor.start a) with
  | some b => check b
  | none => false

theorem fast_iff (a : Snapshot) (n : Nat) (v : Valid w (decode aligned a)) :
    fast a n = true ↔ ∃ r, Projection.capture aligned a n = some r ∧ r.accepts = true := by
  unfold fast Projection.capture
  cases h : GuardedReplay.loop allow aligned w n (MovingReplay.Cursor.start a) with
  | none => simp
  | some b =>
    have good : GuardedReplay.Guarded allow aligned w a b n := GuardedReplay.sound h
    have valid := valid_walk v n
    rw [good.segment.destination] at valid
    simp only [check_iff b valid,Option.map_some,Function.comp_apply,Option.some.injEq,
      exists_eq_left']

/-- The high bits of a stripe phase are ignored. Changing 2 to 7
preserves the masked comparison but fails the strict version. -/
theorem invalid :
    let bad := template + (5 <<< 453)
    bad &&& mask = template ∧ Projection.acceptsWord (Projection.oneWord bad) = false :=
  by decide +kernel

end AtlasFrontier.GainThirtyTwo.Bits
