import Grouped.Diagonal

/-! A second count certificate. The only physical cells read are
(13,242) and (31,260). The third class misses the whole hull. -/
namespace AtlasFrontier.Sample418
open Grouped Grouped.LLLLRLLLRRLRRLLL
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

def reduced36 : Trial := ⟨"LLLLRLLLRRLRRLLL",(1,1),36,
  [⟨12,(1,230),0,2⟩,⟨18,(13,242),2,0⟩]⟩

theorem two_cells {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨6,202,82,64⟩)
    (start : Segment grid (ant band) initial at4386833 4386833)
    (finish : Segment grid (ant band) initial at4409333 4409333) (n : Nat) :
    Along (plan r) (1,1) n ↔ 36 ∣ n := by
  apply by_trials (p:=plan r) (r:=reduced36)
    (by change r.c.drift = _; rw [hc]; rfl) (by decide) 16 _ n
  have center : amount (plan r) (13,242) % 16 = 2 := by
    refine recover hc hb start finish (13,242) [(13,242)] (by decide)
      (by decide) ?_ 0 2 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega
  intro q mem
  simp only [reduced36,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · refine ⟨?_,center⟩
    refine recover hc hb start finish (1,230) [] (by decide)
      (by decide) ?_ 0 0 (by decide) (by decide)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.not_mem_nil] at *
    omega
  · refine ⟨center,?_⟩
    refine recover hc hb start finish (31,260) [(31,260)] (by decide)
      (by decide) ?_ 0 0 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega

end AtlasFrontier.Sample418
