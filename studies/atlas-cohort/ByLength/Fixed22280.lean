import ByLength.Queries
import ByLength.Period22280Data

namespace AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

/-- One exactly counted singleton and 3 more residue tests
also determine the phase-set and forced-site periods. -/
theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨82,-281,91,81⟩)
    (start : Segment grid (ant band) initial at5359050 5359050)
    (finish : Segment grid (ant band) initial at5381330 5381330)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (33,-136) 0 22280 1 parts) :
    Levels (plan r) (1,-1) 42 42 42 := by
  have one : amount (plan r) (33,-136) = 1 := by
    apply Grouped.multiplicity (parts := parts)
    rw [hc]
    exact scan
  refine Grouped.no_reduction (m := 3) (tests := [21, 14, 18]) ?_ (by decide)
    (by decide +kernel) one ?_ ?_ ?_
  · change scale (1,-1) 42 = r.c.drift
    rw [hc]
    rfl
  · rw [hc]
    decide +kernel
  · rw [hc]
    decide +kernel
  intro k mem
  rw [show (ant r.c.band).turns.length = 16 by rw [hc]; rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · have e : amount (plan r) (54,-157) % 16 = 6 := by
      refine Grouped.recover hc hb start finish (54,-157) [(138,-241)]
        (by decide) (by decide) ?_ 0 6 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 3 ≤ amount (plan r) (54,-157) % 16
    rw [e]
    decide
  · have e : amount (plan r) (47,-150) % 16 = 12 := by
      refine Grouped.recover hc hb start finish (47,-150) [(131,-234)]
        (by decide) (by decide) ?_ 0 12 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 3 ≤ amount (plan r) (47,-150) % 16
    rw [e]
    decide
  · have e : amount (plan r) (51,-154) % 16 = 3 := by
      refine Grouped.recover hc hb start finish (51,-154) [(135,-238)]
        (by decide) (by decide) ?_ 0 3 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 3 ≤ amount (plan r) (51,-154) % 16
    rw [e]
    decide

end AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR
