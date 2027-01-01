import Grouped.Forced
import Grouped.Period912Data

/-! The axial case uses two four-cell classes. Their endpoint phase
sums change from 3 to 4 and from 0 to 3, respectively. -/
namespace AtlasFrontier.Grouped.LRLRLRRLLLRLRRRR
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial := trials[71]'(by decide)

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-190,127,34,18⟩)
    (start : Segment grid (ant band) initial at4394004 4394004)
    (finish : Segment grid (ant band) initial at4394916 4394916) :
    ∀ q ∈ trial.probes, amount (plan r) q.site % 16 = q.before ∧
      amount (plan r) (move trial.step q.offset q.site) % 16 = q.after := by
  intro q mem
  change q ∈ [⟨4,(0,128),1,3⟩] at mem
  obtain rfl := List.mem_singleton.mp mem
  constructor
  · refine recover hc hb start finish (0,128)
      [(-184,128),(-176,128),(-168,128),(-160,128)] (by decide) (by decide) ?_
      3 4 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega
  · refine recover hc hb start finish (-4,128)
      [(-188,128),(-180,128),(-172,128),(-164,128)] (by decide) (by decide) ?_
      0 3 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega


/-- Use only the original count probes to rule out shorter periods. -/
theorem from_probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-190,127,34,18⟩)
    (start : Segment grid (ant band) initial at4394004 4394004)
    (finish : Segment grid (ant band) initial at4394916 4394916) (n : Nat) :
    Along (plan r) (-1,0) n ↔ 8 ∣ n :=
  Sample418.by_trials (p := plan r) (r := trial)
    (by change r.c.drift = _; rw [hc]; rfl)
    (List.all_eq_true.mp checked.2.2.2.1 trial (List.getElem_mem _)) 16
    (probes hc hb start finish) n

/-- One exactly counted singleton and one more residue test
also determine the phase-set and forced-site periods. -/
theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-190,127,34,18⟩)
    (start : Segment grid (ant band) initial at4394004 4394004)
    (finish : Segment grid (ant band) initial at4394916 4394916)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (1,141) 0 912 1 parts) :
    Levels (plan r) (-1,0) 8 8 8 := by
  have one : amount (plan r) (1,141) = 1 := by
    apply multiplicity (parts := parts)
    rw [hc]
    exact scan
  refine no_reduction (m := 5) (tests := [4]) ?_ (by decide)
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
  · have e : amount (plan r) (-3,141) % 16 = 7 := by
      refine recover hc hb start finish (-3,141) [(-187,141),(-179,141),(-171,141),(-163,141)]
        (by decide) (by decide) ?_ 4 11 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 5 ≤ amount (plan r) (-3,141) % 16
    rw [e]
    decide

end AtlasFrontier.Grouped.LRLRLRRLLLRLRRRR
