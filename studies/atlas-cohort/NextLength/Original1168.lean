import NextLength.Proposals
import NextLength.Period1168Data

namespace AtlasFrontier.NextLength.LRLRLRRRRLLRLRL.Original
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := reduce 15 <| trials[27]'(by decide)

def groups : List Query := [
  ⟨(0,115),[(-264,115),(-256,115),(-248,115)],2,6⟩,
  ⟨(-4,115),[(-268,115),(-260,115),(-252,115)],0,5⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-269,112,22,29⟩)
    (start : Segment grid (ant band) initial at8463968 8463968)
    (finish : Segment grid (ant band) initial at8465136 8465136) :
    Checked r trial groups 6 := by
  constructor
  · rw [hc]
    decide +kernel
  intro q mem
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    refine measure hc hb start finish (by decide) (by decide) ?_
      (by decide +kernel) (by decide +kernel) <;>
    rintro ⟨x,y⟩ h j u w <;>
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at * <;>
    omega

theorem from_probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-269,112,22,29⟩)
    (start : Segment grid (ant band) initial at8463968 8463968)
    (finish : Segment grid (ant band) initial at8465136 8465136) (n : Nat) :
    Along (plan r) (-1,0) n ↔ 8 ∣ n := by
  exact Sample418.by_trials (p := plan r) (r := trial)
    (by change r.c.drift = _; rw [hc]; rfl)
    (by decide +kernel) _
    (probes hc hb start finish).seen n

end AtlasFrontier.NextLength.LRLRLRRRRLLRLRL.Original
