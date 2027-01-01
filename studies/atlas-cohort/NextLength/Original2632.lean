import NextLength.Proposals
import NextLength.Period2632Data

namespace AtlasFrontier.NextLength.LLRRLRRRLRLLL.Original
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple ByLength
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial : Trial := reduce 13 <| trials[4]'(by decide)

def groups : List Query := [
  ⟨(174,0),[(174,-120),(174,-108),(174,-96)],11,12⟩,
  ⟨(174,-6),[(174,-114),(174,-102),(174,-90)],2,4⟩,
  ⟨(173,0),[(173,-120),(173,-108),(173,-96)],21,32⟩,
  ⟨(173,-4),[(173,-112),(173,-100),(173,-88)],0,0⟩]

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169) :
    Checked r trial groups 12 := by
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
    (hb : r.box = ⟨170,-123,20,36⟩)
    (start : Segment grid (ant band) initial at6808537 6808537)
    (finish : Segment grid (ant band) initial at6811169 6811169) (n : Nat) :
    Along (plan r) (0,-1) n ↔ 12 ∣ n := by
  exact Sample418.by_trials (p := plan r) (r := trial)
    (by change r.c.drift = _; rw [hc]; rfl)
    (by decide +kernel) _
    (probes hc hb start finish).seen n

end AtlasFrontier.NextLength.LLRRLRRRLRLLL.Original
