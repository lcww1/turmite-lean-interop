import ByLength.Queries
import ByLength.Period780Data

namespace AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR.Length
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := (Sample418.byLength[1]'(by decide)).2

def groups : List Query := [
  ⟨(0,-97),[(-272,-97),(-264,-97),(-256,-97)],2,3⟩,
  ⟨(-4,-97),[(-276,-97),(-268,-97),(-260,-97)],0,0⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-279,-97,26,16⟩)
    (start : Segment grid (ant band) initial at5674587 5674587)
    (finish : Segment grid (ant band) initial at5675367 5675367) :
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
    (hb : r.box = ⟨-279,-97,26,16⟩)
    (start : Segment grid (ant band) initial at5674587 5674587)
    (finish : Segment grid (ant band) initial at5675367 5675367) (n : Nat) :
    Along (plan r) (-1,0) n ↔ 8 ∣ n := by
  have mem : ((plan r).p, trial) ∈ Sample418.byLength := by
    rw [show (plan r).p = 780 by change r.c.lag = _; rw [hc]; rfl]
    exact List.getElem_mem (l := Sample418.byLength) (n := 1) (by decide)
  exact Sample418.shorter (p := plan r) (r := trial)
    mem (by change r.c.drift = _; rw [hc]; rfl)
    (probes hc hb start finish).seen n

end AtlasFrontier.ByLength.LRLRLRRLLRLLLRRR.Length
