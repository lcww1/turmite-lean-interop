import NextLength.Anchor
import NextLength.Period1168Data

namespace AtlasFrontier.NextLength.LRLRLRRRRLLRLRL
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def shifted : List Test := [
  ⟨4,⟨(2,116),[(-262,116),(-254,116)],0,7⟩⟩]

/-- The scan supplies the singleton. Only the shifted classes require
endpoint measurements. -/
theorem anchored {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-269,112,22,29⟩)
    (start : Segment grid (ant band) initial at8463968 8463968)
    (finish : Segment grid (ant band) initial at8465136 8465136)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (6,116) 0 1168 1 parts) :
    Anchored r 2 := by
  refine ⟨(6,116),6,shifted,?_,?_,?_,?_,by decide,by decide,?_⟩
  · apply Grouped.multiplicity (parts := parts)
    rw [hc]
    exact scan
  · rw [hc]
    decide +kernel
  · rw [hc]
    decide +kernel
  · rw [hc]
    decide +kernel
  intro x mem
  simp only [shifted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl <;>
    refine ⟨by rw [hc]; decide +kernel,by rw [hc]; decide +kernel,?_⟩ <;>
    refine measure hc hb start finish (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel) <;>
    rintro ⟨x,y⟩ h j u w <;>
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at * <;>
    omega

theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-269,112,22,29⟩)
    (start : Segment grid (ant band) initial at8463968 8463968)
    (finish : Segment grid (ant band) initial at8465136 8465136)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (6,116) 0 1168 1 parts) :
    Levels (plan r) (-1,0) 8 8 8 :=
  (anchored hc hb start finish scan).levels
    (by rw [hc]; decide +kernel) (by rw [hc]; decide +kernel)
    (by rw [hc]; rfl) (by decide)

end AtlasFrontier.NextLength.LRLRLRRRRLLRLRL
