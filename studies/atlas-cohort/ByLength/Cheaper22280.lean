import ByLength.Queries
import ByLength.Period22280Data

namespace AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR.Cheaper
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := Sample418.proposals[0]'(by decide)

def groups : List Query := [
  ⟨(8,-168),[(92,-252)],0,1⟩,
  ⟨(22,-182),[(106,-266)],0,0⟩,
  ⟨(29,-189),[(113,-273)],0,0⟩,
  ⟨(38,-198),[],0,0⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨82,-281,91,81⟩)
    (start : Segment grid (ant band) initial at5359050 5359050)
    (finish : Segment grid (ant band) initial at5381330 5381330) :
    Checked r trial groups 3 := by
  constructor
  · rw [hc]
    decide +kernel
  intro q mem
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    refine measure hc hb start finish (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel) <;>
    rintro ⟨x,y⟩ h j u w <;>
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at * <;>
    omega

theorem from_probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨82,-281,91,81⟩)
    (start : Segment grid (ant band) initial at5359050 5359050)
    (finish : Segment grid (ant band) initial at5381330 5381330) (n : Nat) :
    Along (plan r) (1,-1) n ↔ 42 ∣ n := by
  exact Sample418.sufficient (p := plan r) (r := trial)
    (List.getElem_mem _) (by change r.c.drift = _; rw [hc]; rfl)
    (probes hc hb start finish).seen n

end AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR.Cheaper
