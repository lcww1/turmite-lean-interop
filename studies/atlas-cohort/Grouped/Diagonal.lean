import Grouped.Forced
import Grouped.Period22500Data

/-! Three classes, with one used twice. Both comparisons require
allowing nonzero starting phases and unreduced totals above 16. -/
namespace AtlasFrontier.Grouped.LLLLRLLLRRLRRLLL
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option Elab.async false

def trial := trials[34]'(by decide)

theorem probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨6,202,82,64⟩)
    (start : Segment grid (ant band) initial at4386833 4386833)
    (finish : Segment grid (ant band) initial at4409333 4409333) :
    ∀ q ∈ trial.probes, amount (plan r) q.site % 16 = q.before ∧
      amount (plan r) (move trial.step q.offset q.site) % 16 = q.after := by
  have common : amount (plan r) (0,179) % 16 = 13 := by
    refine recover hc hb start finish (0,179) [(36,215),(72,251)] (by decide)
      (by decide) ?_ 13 26 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega
  intro q mem
  change q ∈ [⟨18,(0,179),13,15⟩,⟨12,(0,179),13,15⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> refine ⟨common, ?_⟩
  · refine recover hc hb start finish (18,197) [(54,233)] (by decide)
      (by decide) ?_ 0 15 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega
  · refine recover hc hb start finish (12,191) [(48,227),(84,263)] (by decide)
      (by decide) ?_ 8 23 (by decide +kernel) (by decide +kernel)
    rintro ⟨x,y⟩ h k u v
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
      claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
    omega


/-- Use only the original count probes to rule out shorter periods. -/
theorem from_probes {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨6,202,82,64⟩)
    (start : Segment grid (ant band) initial at4386833 4386833)
    (finish : Segment grid (ant band) initial at4409333 4409333) (n : Nat) :
    Along (plan r) (1,1) n ↔ 36 ∣ n :=
  Sample418.by_trials (p := plan r) (r := trial)
    (by change r.c.drift = _; rw [hc]; rfl)
    (List.all_eq_true.mp checked.2.2.2.1 trial (List.getElem_mem _)) 16
    (probes hc hb start finish) n

/-- One exactly counted singleton and two more residue tests
also determine the phase-set and forced-site periods. -/
theorem spectrum {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨6,202,82,64⟩)
    (start : Segment grid (ant band) initial at4386833 4386833)
    (finish : Segment grid (ant band) initial at4409333 4409333)
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan claim (32,240) 0 22500 1 parts) :
    Levels (plan r) (1,1) 36 36 36 := by
  have one : amount (plan r) (32,240) = 1 := by
    apply multiplicity (parts := parts)
    rw [hc]
    exact scan
  refine no_reduction (m := 5) (tests := [12, 18]) ?_ (by decide)
    (by decide +kernel) one ?_ ?_ ?_
  · change scale (1,1) 36 = r.c.drift
    rw [hc]
    rfl
  · rw [hc]
    decide +kernel
  · rw [hc]
    decide +kernel
  intro k mem
  rw [show (ant r.c.band).turns.length = 16 by rw [hc]; rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · have e : amount (plan r) (44,252) % 16 = 6 := by
      refine recover hc hb start finish (44,252) [(8,216),(44,252)]
        (by decide) (by decide) ?_ 0 6 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 5 ≤ amount (plan r) (44,252) % 16
    rw [e]
    decide
  · have e : amount (plan r) (50,258) % 16 = 14 := by
      refine recover hc hb start finish (50,258) [(14,222),(50,258)]
        (by decide) (by decide) ?_ 0 14 (by decide +kernel) (by decide +kernel)
      rintro ⟨x,y⟩ h j u v
      simp only [TurmiteLean.Highways.Frontier.Panel.Inside, Short62.Claim.drift,
        claim, band, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at *
      omega
    change 5 ≤ amount (plan r) (50,258) % 16
    rw [e]
    decide

end AtlasFrontier.Grouped.LLLLRLLLRRLRRLLL
