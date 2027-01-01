import ByLength.Queries
import ByLength.Period22280Data

namespace AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR.Original
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := trials[39]'(by decide)

def groups : List Query := [
  ⟨(0,-130),[(84,-214),(126,-256)],0,1⟩,
  ⟨(21,-151),[(105,-235),(147,-277)],0,12⟩,
  ⟨(14,-144),[(98,-228),(140,-270)],0,0⟩,
  ⟨(6,-136),[(90,-220),(132,-262)],6,12⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨82,-281,91,81⟩)
    (start : Segment grid (ant band) initial at5359050 5359050)
    (finish : Segment grid (ant band) initial at5381330 5381330) :
    Checked r trial groups 8 := by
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
  exact Sample418.by_trials (p := plan r) (r := trial)
    (by change r.c.drift = _; rw [hc]; rfl)
    (List.all_eq_true.mp checked.2.2.2.1 trial (List.getElem_mem _)) _
    (probes hc hb start finish).seen n

end AtlasFrontier.ByLength.LLLRRRLLRRRLRLRR.Original
