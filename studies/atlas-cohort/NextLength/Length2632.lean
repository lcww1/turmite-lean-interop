import NextLength.Proposals
import NextLength.Period2632Data

namespace AtlasFrontier.NextLength.LLRRLRRRLRLLL.Length
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := (Sample418.byLength[2]'(by decide)).2

def groups : List Query := [
  ⟨(174,0),[(174,-120),(174,-108),(174,-96)],11,12⟩,
  ⟨(174,-6),[(174,-114),(174,-102),(174,-90)],2,4⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169) :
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
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169) (n : Nat) :
    Along (plan r) (0,-1) n ↔ 12 ∣ n := by
  have mem : ((plan r).p, trial) ∈ Sample418.byLength := by
    rw [show (plan r).p = 2632 by change r.c.lag = _; rw [hc]; rfl]
    exact List.getElem_mem (l := Sample418.byLength) (n := 2) (by decide)
  exact Sample418.shorter (p := plan r) (r := trial)
    mem (by change r.c.drift = _; rw [hc]; rfl)
    (probes hc hb start finish).seen n

end AtlasFrontier.NextLength.LLRRLRRRLRLLL.Length
