import ByLength.Queries
import ByLength.Period780Data

namespace AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

/-- One exactly counted singleton and 1 more residue test
also determine the phase-set and forced-site periods. -/
theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-279,-97,26,16⟩)
    (start : Segment grid (ant band) initial at5674587 5674587)
    (finish : Segment grid (ant band) initial at5675367 5675367)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (5,-94) 0 780 1 parts) :
    Levels (plan r) (-1,0) 8 8 8 := by
  have one : amount (plan r) (5,-94) = 1 := by
    apply Grouped.multiplicity (parts := parts)
    rw [hc]
    exact scan
  refine Grouped.no_reduction (m := 5) (tests := [4]) ?_ (by decide)
    (by decide +kernel) one ?_ ?_ ?_
  · change scale (-1,0) 8 = r.c.drift
    rw [hc]
    rfl
  · rw [hc]
    decide +kernel
  · rw [hc]
    decide +kernel
  intro k mem
  rw [show (ant r.c.band).turns.length = 16 by rw [hc]; rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · have e : amount (plan r) (1,-94) % 16 = 8 := by
      refine Grouped.recover hc hb start finish (1,-94) [(-279,-94),(-271,-94),(-263,-94),(-255,-94)]
        (by decide) (by decide) ?_ 12 20 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 5 ≤ amount (plan r) (1,-94) % 16
    rw [e]
    decide

end AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR
