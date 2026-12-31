import PilotTwentyFour.Plans

/-! If the frame boundaries have coordinates divisible by 16, covering
the preceding checkpoint forces the entire smaller starting frame.
The next argument puts *any* such rectangle into margin coordinates. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop
open PilotSixteen (Margins)
set_option autoImplicit false
set_option maxHeartbeats 9000000

def Aligned (f : Replay.Frame) :=
  f.west % 16 = 0 ∧ f.south % 16 = 0 ∧ f.width % 16 = 0 ∧ f.height % 16 = 0

/-- The previous proof's sharp coordinate limits. -/
def Anchor (f : Replay.Frame) :=
  f.west ≤ -174 ∧ 154 < f.west+f.width ∧ f.south ≤ -176 ∧ 164 < f.south+f.height

def layers (f : Replay.Frame) : Margins :=
  ⟨(-176-f.west).toNat / 16,(f.west+f.width-160).toNat / 16,
   (-176-f.south).toNat / 16,(f.south+f.height-176).toNat / 16⟩

theorem aligned_grow (m : Margins) : Aligned (grow small m) := by
  simp only [Aligned,grow,small]
  omega

/-- The encoding bit count is irrelevant to containment or tile capacity. -/
theorem recover {f : Replay.Frame} (h : Aligned f) (a : Anchor f) :
    (∀ z, (grow small (layers f)).Inside z ↔ f.Inside z) ∧
    slots small (layers f) = area f := by
  unfold Aligned at h
  unfold Anchor at a
  have dims : (grow small (layers f)).west = f.west ∧
      (grow small (layers f)).south = f.south ∧
      (grow small (layers f)).width = f.width ∧
      (grow small (layers f)).height = f.height := by
    simp only [grow,small,layers]
    omega
  obtain ⟨x,y,w,t⟩ := dims
  simp only [slots,area,Replay.Frame.Inside,x,y,w,t,iff_self,implies_true,and_self]

theorem aligned_test {w : Word} {p : Nat → Margins} {t b : Nat} (h : Exact w small p b)
    (ht : t ≤ b) (f : Replay.Frame) (hf : Aligned f) (ha : Anchor f) :
    (∀ i, i < t → f.Inside (pos w blank i)) ↔ Sub (p t) (layers f) := by
  rw [← h _ ht]
  unfold Fits
  simp only [(recover hf ha).1]

theorem minimum_aligned {w : Word} {p : Nat → Margins} {t b : Nat} (h : Exact w small p b)
    (ht : t ≤ b) {f : Replay.Frame} (hf : Aligned f) (ha : Anchor f)
    (covered : ∀ i, i < t → f.Inside (pos w blank i)) :
    slots small (p t) ≤ area f := by
  rw [← (recover hf ha).2]
  exact slots_mono ((aligned_test h ht f hf ha).mp covered)

end AtlasFrontier.PilotTwentyFour
