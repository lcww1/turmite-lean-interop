import NextLength.Anchor
import NextLength.Period2632Data

namespace AtlasFrontier.NextLength.LLRRLRRRLRLLL
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def shifted : List Test := [
  ⟨6,⟨(188,-2),[(188,-122),(188,-110),(188,-98)],2,6⟩⟩,
  ⟨4,⟨(188,0),[(188,-120),(188,-108),(188,-96)],4,10⟩⟩]

/-- The scan supplies the singleton. Only the shifted classes require
endpoint measurements. -/
theorem anchored {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (188,4) 0 2632 1 parts) :
    Anchored r 6 := by
  refine ⟨(188,4),3,shifted,?_,?_,?_,?_,by decide,by decide,?_⟩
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
  rcases mem with rfl | rfl <;>
    refine ⟨by rw [hc]; decide +kernel,by rw [hc]; decide +kernel,?_⟩ <;>
    refine measure hc hb start finish (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel) <;>
    rintro ⟨x,y⟩ h j u w <;>
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at * <;>
    omega

theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (188,4) 0 2632 1 parts) :
    Levels (plan r) (0,-1) 12 12 12 :=
  (anchored hc hb start finish scan).levels
    (by rw [hc]; decide +kernel) (by rw [hc]; decide +kernel)
    (by rw [hc]; rfl) (by decide)

end AtlasFrontier.NextLength.LLRRLRRRLRLLL
