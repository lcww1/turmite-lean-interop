import GainSixteen.Entrance

/-! The forward coverage test shows the comparisons suffice. A second,
converse test checks that every selected digit lies in the entrance scope
and that the expected numbers contain no bits outside their masks. -/
namespace AtlasFrontier.GainSixteen.ExactMask
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteLean.Highways.Frontier
open GainOnly (Test accepts)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] TurmiteLean.Highways.orbit

/-- Propose a physical cell for a tile key and a digit index. Its key,
index and membership are checked separately. -/
def address (f : Replay.Frame) (key j : Nat) : Cell :=
  let stride := (f.width+15)/16
  (f.west + (16*(key%stride)+j%16 : Nat), f.south + (16*(key/stride)+j/16 : Nat))

def inScope (b : Zone) (copies : Nat) (z : Cell) : Bool :=
  (List.range copies).any fun k =>
    let x := (z.1 - (k:Int)*b.drift.1,z.2 - (k:Int)*b.drift.2)
    decide (b.flag x ∧ z = TurmiteLean.Highways.Frontier.shift b.drift k x)

theorem scope {b : Zone} {copies : Nat} {z : Cell} (ok : inScope b copies z = true) :
    b.Scope z := by
  obtain ⟨k,_,h⟩ := List.any_eq_true.mp ok
  exact ⟨_,k,of_decide_eq_true h⟩

def precise (r : Window) (bits : Nat) (b : Zone) (a : Packed) (m : Test) : Bool :=
  let f := r.frame bits
  decide (m.mask < 2^(bits*256) ∧ m.expected &&& m.mask = m.expected) &&
  (List.range 256).all fun j =>
    let z := address f m.key j
    decide (f.digit m.mask j = 0) ||
    (inScope b r.copies z && decide
      (f.Inside z ∧ tile f z = m.key ∧ slot f z = j ∧
       f.digit m.expected j = (b.expand a).symbols z))

private theorem digit_bit (f : Replay.Frame) (v i : Nat) (pos : 0 < f.bits) :
    (f.digit v (i/f.bits)).testBit (i%f.bits) = v.testBit i := by
  rw [Replay.Frame.digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.div_add_mod,
    decide_eq_true (Nat.mod_lt i pos),Bool.true_and]

variable {r : Window} {bits T : Nat} {b : Zone} {a : Packed} {s : Snapshot} {ms : List Test}

/-- Each mask is forced by the entrance data. The comparison may select
individual bits or whole digits. -/
theorem necessary {m : Test} (pos : 0 < bits) (ok : precise r bits b a m = true)
    (agree : ∀ z, b.Scope z → read (r.frame bits) s.board z = (b.expand a).symbols z) :
    m.pass s = true := by
  let f := r.frame bits
  have positive : 0 < f.bits := pos
  simp only [precise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true] at ok
  unfold Test.pass
  apply decide_eq_true
  apply Nat.eq_of_testBit_eq
  intro i
  have supported := congrArg (fun n : Nat => n.testBit i) ok.1.2
  change (m.expected &&& m.mask).testBit i = m.expected.testBit i at supported
  rw [← supported,Nat.testBit_and,Nat.testBit_and]
  cases bit : m.mask.testBit i with
  | false => simp
  | true =>
    have lt : i < bits*256 := by
      apply Nat.lt_of_not_le
      intro high
      have bound := Nat.lt_of_lt_of_le ok.1.1 (Nat.pow_le_pow_right (by decide : 0 < 2) high)
      rw [Nat.testBit_lt_two_pow bound] at bit
      contradiction
    have j : i/f.bits < 256 := (Nat.div_lt_iff_lt_mul positive).mpr
      ((Nat.mul_comm bits 256) ▸ lt : i < 256*bits)
    rcases ok.2 _ j with zero | ⟨onRay,inside,key,slotEq,phase⟩
    · rw [← digit_bit f _ _ positive,zero] at bit
      simp at bit
    have cell := agree _ (scope onRay)
    rw [SparseReplay.read,ite_eq_left inside,key,slotEq,← phase] at cell
    have eq := congrArg (fun v : Nat => v.testBit (i%f.bits)) cell
    change (f.digit (s.board.lookup m.key) (i/f.bits)).testBit (i%f.bits) =
      (f.digit m.expected (i/f.bits)).testBit (i%f.bits) at eq
    rw [digit_bit f _ _ positive,digit_bit f _ _ positive] at eq
    rw [eq]

/-- Equivalence without requiring a write bound on earlier times. -/
theorem iff_entry (pos : 0 < bits) (cut : r.finished b = true)
    (covers : GainOnly.complete r bits b a ms = true)
    (exactly : ms.all (precise r bits b a) = true)
    (reached : walk (ant b) blank T = decode (r.frame bits) s) :
    accepts a ms s = true ↔ b.Entry a (TurmiteLean.Highways.orbit b.word T) := by
  refine ⟨GainOnly.masked_entry reached cut covers,fun hit => ?_⟩
  rw [show walk (ant b) blank T =
      PowerTransfer.state (TurmiteLean.Highways.orbit b.word T) by
        rw [← TurmiteLean.Highways.Memory.walk_blank]
        exact PowerTransfer.walk_eq b.word TurmiteLean.Highways.blank T] at reached
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have pose := hit.cell
    rw [shift_zero] at pose
    exact (congrArg State.cell reached).symm.trans pose
  · exact (congrArg State.heading reached).symm.trans (congrArg PowerTransfer.side hit.heading)
  intro m mem
  apply necessary pos (List.all_eq_true.mp exactly m mem)
  intro z hz
  have eq := hit.field z hz
  rw [shift_zero] at eq
  exact (congrArg (fun u : State => u.symbols z) reached).symm.trans eq

theorem computed : tests.all (precise GainOnly.screen 3 LastFailure.LLRRLLR.band
    LastFailure.LLRRLLR.start) = true := by decide +kernel

end AtlasFrontier.GainSixteen.ExactMask
