import GainTwentyFour.Columns

/-! The 31-digit sample and six independently variable turns.
Three sampled digits are zero. Their sites are deliberately allowed
by the departure guard even when their phases have wrapped. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open Probe LastFailure.LLRRLLR GainSixteen
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def region (z : Cell) :=
  (-175 ≤ z.1 ∧ z.1 ≤ -169 ∧ 90 ≤ z.2 ∧ z.2 ≤ 92) ∨
  (-174 ≤ z.1 ∧ z.1 ≤ -169 ∧ z.2 = 93) ∨
  (-173 ≤ z.1 ∧ z.1 ≤ -170 ∧ z.2 = 94)

instance (z : Cell) : Decidable (region z) := by unfold region; infer_instance

def allow (z : Cell) := decide (-169 < z.1 ∨ z.2 < 90 ∨ region z)

def sample := broad.cells.filter (fun z => decide (region z))

def digit (z : Cell) :=
  let i := (z.1+175).toNat + 7 * (z.2-90).toNat
  (0x1224072c441646471ac438d821 >>> (3*i)) % 8

theorem size : sample.Nodup ∧ sample.length = 31 ∧
    sample.filter (fun z => decide (digit z = 0)) = [(-173,90),(-173,91),(-172,92)] :=
  by decide +kernel

theorem sampled (z : Cell) : z ∈ sample ↔ region z := by
  rw [sample,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨broad.covers (by simp only [broad,Panel.Inside,region] at *; omega),h⟩⟩

def Digits (s : State) := ∀ z ∈ sample, s.symbols z = digit z

structure Early (s : State) : Prop where
  head : pose s = top
  clear : ∀ z, allow z = false → s.symbols z = 0

def Matched (s : State) := LocalReplay.Match Ray.anchor s broad.cells (0,0)

theorem Early.view {s : State} (h : Early s) : showAt taps s = beginView := by
  simp only [showAt,beginView,h.head,Display.mk.injEq,true_and]
  apply List.map_congr_left
  intro z hz
  have zero : (taps.all fun u => !allow u) = true := by decide +kernel
  have off : allow z = false := by simpa using (List.all_eq_true.mp zero z hz)
  rw [h.clear z off]

theorem Matched.view {s : State} (h : Matched s) : showAt taps s = endView := by
  have eq : showAt taps s = showAt taps Ray.anchor := by
    simp only [showAt,Display.mk.injEq]
    refine ⟨?_,?_⟩
    · simp [pose,h.cell,h.heading,TurmiteInterop.shift]
    apply List.map_congr_left
    intro z hz
    have cover : (taps.all fun u => decide (u ∈ broad.cells)) = true := by decide +kernel
    have d := h.phases z (of_decide_eq_true (List.all_eq_true.mp cover z hz))
    simp only [TurmiteInterop.shift,Int.add_zero] at d
    rw [d]
  rw [eq]
  decide +kernel

variable {s : State}

theorem right_test (h : Early s) (valid : Valid w s) :
    turns w s 12 = descent ↔ Right s :=
  turns_test valid h.head (fun y lo hi => h.clear _ (by simp [allow,region]; omega))

theorem snapshot (h : Early s) (ok : turns w s 12 = descent) :
    pose (walk w s 12) = bottom ∧ ∀ z, (walk w s 12).symbols z =
      if z ∈ sites top descent then (s.symbols z+1)%7 else s.symbols z := by
  have e := Probe.endpoint w s descent (by rw [h.head]; exact once) ok
  rw [h.head] at e
  exact e

attribute [local irreducible] walk

theorem digits_iff (h : Early s) (ok : turns w s 12 = descent) :
    Matched (walk w s 12) ↔ Digits s := by
  obtain ⟨atEnd,update⟩ := snapshot h ok
  have known : (broad.cells.all fun z => decide (
      (region z → z ∉ sites top descent ∧ digit z = Ray.anchor.symbols z) ∧
      (¬ region z → allow z = false ∧ (if z ∈ sites top descent then 1 else 0) = Ray.anchor.symbols z)))
        = true := by decide +kernel
  have facts (z : Cell) (mem : z ∈ broad.cells) := of_decide_eq_true (List.all_eq_true.mp known z mem)
  constructor
  · intro hit z mem
    have p := (List.mem_filter.mp mem).1
    have info := (facts z p).1 ((sampled z).mp mem)
    have got := hit.phases z p
    rw [show TurmiteInterop.shift (0,0) z = z by simp [TurmiteInterop.shift],update,ite_eq_right info.1] at got
    exact got.trans info.2.symm
  · intro digits
    refine ⟨?_,?_,?_⟩
    · refine (congrArg Pose.cell atEnd).trans ?_; decide +kernel
    · refine (congrArg Pose.face atEnd).trans ?_; decide +kernel
    intro z hz
    rw [show TurmiteInterop.shift (0,0) z = z by simp [TurmiteInterop.shift],update]
    by_cases mem : region z
    · have info := (facts z hz).1 mem
      rw [ite_eq_right info.1,digits z ((sampled z).mpr mem),info.2]
    · have info := (facts z hz).2 mem
      rw [h.clear _ info.1]
      exact info.2

/-- For a guarded starting state, the pose and 110 phases of the panel at
move twelve are equivalent to 31 digits and six turn tests at move zero. -/
theorem match_iff (h : Early s) (valid : Valid w s) :
    Matched (walk w s 12) ↔ Digits s ∧ Right s := by
  constructor
  · intro matched
    have ok := forced h.view matched.view
    exact ⟨(digits_iff h ok).mp matched,(right_test h valid).mp ok⟩
  rintro ⟨digits,yes⟩
  exact (digits_iff h ((right_test h valid).mpr yes)).mpr digits

end AtlasFrontier.GainTwentyFour.Columns
