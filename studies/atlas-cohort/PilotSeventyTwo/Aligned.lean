import PilotSeventyTwo.Penalty
import PilotTwentyFour.Aligned

/-! Put any aligned frame containing the preceding prefix into margins
over the forced 35 by 35 rectangle. -/
namespace AtlasFrontier.PilotSeventyTwo
open TurmiteInterop
open PilotSixteen (Margins)
open PilotTwentyFour (Aligned grow slots area Exact Sub Fits slots_mono)
set_option autoImplicit false
set_option maxHeartbeats 9000000

def Anchor (f : Replay.Frame) :=
  f.west ≤ -288 ∧ 272 ≤ f.west+f.width ∧ f.south ≤ -288 ∧ 272 ≤ f.south+f.height

def layers (f : Replay.Frame) : Margins :=
  ⟨(-288-f.west).toNat / 16,(f.west+f.width-272).toNat / 16,
   (-288-f.south).toNat / 16,(f.south+f.height-272).toNat / 16⟩

theorem aligned_grow (m : Margins) : Aligned (grow grid0 m) := by
  change Aligned (grow ⟨-288,-288,560,560,4⟩ m)
  simp only [Aligned,grow]
  omega

/-- The encoding bit count is irrelevant to containment or tile capacity. -/
theorem recover {f : Replay.Frame} (h : Aligned f) (a : Anchor f) :
    (∀ z, (grow grid0 (layers f)).Inside z ↔ f.Inside z) ∧
    slots grid0 (layers f) = area f := by
  unfold Aligned at h
  unfold Anchor at a
  have dims : (grow grid0 (layers f)).west = f.west ∧
      (grow grid0 (layers f)).south = f.south ∧
      (grow grid0 (layers f)).width = f.width ∧
      (grow grid0 (layers f)).height = f.height := by
    have frame : grid0 = (⟨-288,-288,560,560,4⟩ : Replay.Frame) := rfl
    simp only [grow,frame,layers]
    omega
  obtain ⟨x,y,w,t⟩ := dims
  simp only [slots,area,Replay.Frame.Inside,x,y,w,t,iff_self,implies_true,and_self]

theorem aligned_test {w : Word} {p : Nat → Margins} {t b : Nat} (h : Exact w grid0 p b)
    (ht : t ≤ b) (f : Replay.Frame) (hf : Aligned f) (ha : Anchor f) :
    (∀ i, i < t → f.Inside (pos w blank i)) ↔ Sub (p t) (layers f) := by
  rw [← h _ ht]
  unfold Fits
  simp only [(recover hf ha).1]

theorem minimum_aligned {w : Word} {p : Nat → Margins} {t b : Nat} (h : Exact w grid0 p b)
    (ht : t ≤ b) {f : Replay.Frame} (hf : Aligned f) (ha : Anchor f)
    (covered : ∀ i, i < t → f.Inside (pos w blank i)) :
    slots grid0 (p t) ≤ area f := by
  rw [← (recover hf ha).2]
  exact slots_mono ((aligned_test h ht f hf ha).mp covered)

end AtlasFrontier.PilotSeventyTwo
