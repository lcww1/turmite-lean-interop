import Short4000.Paired
import Short4000.Batch4
import Short4000.RegionLLRRLLRRRLRLL

/-! Three interior paired slides on the lag-386 path. The first precedes
the earliest rectangle. Both later slides preserve every legal lag. -/
namespace AtlasFrontier.Short4000.LLRRLLRRRLRLL
open TurmiteLean.Highways.Frontier LastFailure LastFailure.Edges
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem at14 : Short38.Paired result 14 :=
  Short38.locate (xs := path) seg3778752 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem at144 : Short38.Paired result 144 :=
  Short38.locate (xs := path) seg3778752 (by decide +kernel) plan[4] plan[5]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem at270 : Short38.Paired result 270 :=
  Short38.locate (xs := path) seg3778752 (by decide +kernel) plan[6] plan[7]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

def offsets : List Nat := [14,144,270]

theorem slides {f : Nat → Panel} (h : Short38.Windows result f) :
    changed (f 385) (f 386) = 0 ∧
    doubles band.word 3778752 386 f 386 = 3 ∧
    doubles band.word 3778752 386 f 385 = 3 ∧
    ∀ i, i < 386 →
      (joint band.word 386 (3778752+i) (f i) (f (i+1)) = 1 ↔ i ∈ offsets) := by
  refine filled (r:=result) offsets (by decide) (by decide) ?_ h
  intro i mem
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨by decide,at14⟩
  · exact ⟨by decide,at144⟩
  · exact ⟨by decide,at270⟩

/-- At both ends of every paired slide, the two later slides and only
those two have a passing rectangle for each positive multiplier. -/
theorem sides {f : Nat → Panel} (h : Short38.Windows result f) {i : Nat} (lt : i < 386)
    (pair : joint band.word 386 (3778752+i) (f i) (f (i+1)) = 1)
    {k m : Nat} (side : k ≤ 1) (hm : 0 < m) :
    Good band.word (3778752+i+k) (386*m) (scale (3,-3) m) ↔ i = 144 ∨ i = 270 := by
  have mem := ((slides h).2.2.2 i lt).mp pair
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at mem
  change Good claim.word _ (claim.lag*m) (scale claim.drift m) ↔ _
  rw [spectrum, Nat.mul_div_cancel_left m proved.positive]
  have lower : claim.atBox = 3778836 := rfl
  refine ⟨fun ok => ?_,fun later => ⟨?_,Nat.mul_pos proved.positive hm,⟨m,rfl⟩,rfl⟩⟩
  · have := ok.1
    omega
  omega

end AtlasFrontier.Short4000.LLRRLLRRRLRLL
