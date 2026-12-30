import GainTwentyFour.Minimum
import GainTwentyFour.Guard

/-! Test the supplied start of the 147-move terminal segment.
The equality connecting it to the blank run remains a hypothesis. -/
namespace AtlasFrontier.GainTwentyFour.Supplied
open TurmiteInterop TurmiteInterop.SparseReplay LastFailure.LLRRLLR
open GainOnly (late point)
open Columns
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

abbrev frame := GainOnly.pad.target
abbrev proposed := decode frame (point 85)

/-- A four-bit tile can be checked 256 sites at a time. Set the low bit
of each nibble if the high bit is set or all three low bits are set. -/
def bad (x : Nat) := ((x >>> 3) ||| ((x >>> 2) &&& (x >>> 1) &&& x)) &&& ((2^1024-1)/15)

theorem digit {x : Nat} (h : bad x = 0) {j : Nat} (lt : j < 256) : frame.digit x j < 7 := by
  have mask : ∀ i : Fin 256, Nat.testBit ((2^1024-1)/15) (4*i.val) = true := by decide +kernel
  have checked := congrArg (fun n : Nat => n.testBit (4*j)) h
  simp only [bad,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.zero_testBit,
    show Nat.testBit ((2^1024-1)/15) (4*j) = true from mask ⟨j,lt⟩,Bool.and_true] at checked
  have table : ∀ a : Fin 16, (a.val.testBit 3 ||
      (a.val.testBit 2 && a.val.testBit 1 && a.val.testBit 0)) = false → a.val < 7 :=
    by decide +kernel
  change (x >>> (4*j)) % 2^4 < 7
  apply table ⟨(x >>> (4*j)) % 2^4, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simpa [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm] using checked

private theorem terminal_digits :
    ((List.range 650).all fun k => decide (bad (late.board.lookup k) = 0)) = true := by
  decide +kernel

theorem valid : Valid w (decode frame late) := by
  intro z
  change read frame late.board z < 7
  rw [SparseReplay.read]
  split
  · rename_i inside
    have tileBound : tile frame z < 650 := by
      change (⟨-200,-208,416,400,4⟩ : Replay.Frame).Inside z at inside
      simp only [Replay.Frame.Inside] at inside
      change (z.1- -200).toNat/16 + 26*((z.2- -208).toNat/16) < 650
      omega
    have slotBound : slot frame z < 256 := by unfold slot; omega
    have row := List.all_eq_true.mp terminal_digits _ (List.mem_range.mpr tileBound)
    exact digit (of_decide_eq_true row) slotBound
  decide

theorem guarded : GuardedReplay.Guarded allow frame w late (point 85) 85 :=
  GuardedReplay.certify (by decide +kernel)

theorem checked : accepts frame (point 85) = true := by decide +kernel

theorem threes : ∀ z ∈ stripe, proposed.symbols z = 3 := by
  have got : (stripe.all fun z => decide (proposed.symbols z = 3)) = true := by decide +kernel
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp got z hz)

/-- Only two tile columns of the supplied snapshot meet the quadrant. -/
theorem initial_clear : Clear (decode frame late) := by
  let probes := (List.range 102).flatMap fun (y : Nat) =>
    (List.range 32).map fun (x : Nat) => ((x:Int)-200,(y:Int)+90)
  have all : (probes.all fun z => allow z || decide (read frame late.board z = 0)) =
      true := by unfold probes; decide +kernel
  rintro ⟨x,y⟩ off
  change read frame late.board (x,y) = 0
  by_cases inside : frame.Inside (x,y)
  · have mem : (x,y) ∈ probes := by
      simp only [probes,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
      simp only [Replay.Frame.Inside, frame, GainOnly.pad, Continue.Padding.target,
        Continue.Padding.width, Continue.Padding.height] at inside
      simp only [allow,decide_eq_false_iff_not,not_or] at off
      exact ⟨(y-90).toNat,by omega,(x+200).toNat,by omega,by omega,by omega⟩
    have ok := List.all_eq_true.mp all _ mem
    simpa only [off,Bool.false_or,decide_eq_true_eq] using ok
  simp [SparseReplay.read,inside]

theorem clear : Clear proposed := by
  have h := untouched initial_clear guarded.inside
  rw [guarded.segment.destination] at h
  exact h

attribute [local irreducible] walk
theorem candidate_ok : Candidate proposed := by
  obtain ⟨pose,digits,right⟩ := (tested frame (point 85)).mp checked
  have v := valid_walk valid 85
  rw [guarded.segment.destination] at v
  have h : Early proposed := ⟨pose,clear⟩
  exact ⟨v,h,(target_iff h v).mpr ⟨digits,right⟩⟩

theorem finite : Painted proposed := by
  let box : TurmiteLean.Highways.Frontier.Panel := ⟨-200,-208,416,400⟩
  refine ⟨box.cells,?_⟩
  intro z miss
  have off : ¬ frame.Inside z := fun inside => miss (box.covers inside)
  simp [proposed,SparseReplay.decode,SparseReplay.read,off]

theorem classification : Classified band proposed 62 204 1 true := candidate_ok.classification finite

theorem trace : Represents proposed 364 := by
  have c := candidate_ok
  have agree : ∀ z ∈ stripe, proposed.symbols z = (family 364).symbols z := by
    have ok : (stripe.all fun z => decide ((family 364).symbols z = 3)) = true := by decide +kernel
    intro z hz
    exact (threes z hz).trans (of_decide_eq_true (List.all_eq_true.mp ok z hz)).symm
  exact fun i => ⟨(c.same (candidate 364) i).1, (c.agree_iff (candidate 364)).mpr agree i⟩

end AtlasFrontier.GainTwentyFour.Supplied
