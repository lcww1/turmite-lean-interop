import NextLength.Proposals
import NextLength.Period1168Data

namespace AtlasFrontier.NextLength.LRLRLRRRRLLRLRL.Length
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := (Sample418.byLength[3]'(by decide)).2

def groups : List Query := [
  ⟨(1,114),[(-263,114),(-255,114)],0,4⟩,
  ⟨(-3,114),[(-267,114),(-259,114),(-251,114)],0,3⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-269,112,22,29⟩)
    (start : Segment grid (ant band) initial at8463968 8463968)
    (finish : Segment grid (ant band) initial at8465136 8465136) :
    Checked r trial groups 5 := by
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
  have mem : ((plan r).p, trial) ∈ Sample418.byLength := by
    rw [show (plan r).p = 1168 by change r.c.lag = _; rw [hc]; rfl]
    exact List.getElem_mem (l := Sample418.byLength) (n := 3) (by decide)
  exact Sample418.shorter (p := plan r) (r := trial)
    mem (by change r.c.drift = _; rw [hc]; rfl)
    (probes hc hb start finish).seen n

end AtlasFrontier.NextLength.LRLRLRRRRLLRLRL.Length
