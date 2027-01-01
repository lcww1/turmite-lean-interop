import Sample403.Pending
import TurmiteInterop.ResidueProbe

/-! Read the grouped trials with the standalone library criterion. -/
namespace AtlasFrontier.Sample418
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- The formal walk intervenes only in the bridge to the eventual counts.
The test of the finite list works with any displacement and alphabet. -/
theorem by_trials {w : Word} {p : Plan w blank} {r : Trial}
    (disp : p.v = scale r.step r.span) (checked : r.check = true) (b : Nat)
    (seen : ∀ q ∈ r.probes, amount p q.site % b = q.before ∧
      amount p (move r.step q.offset q.site) % b = q.after) (n : Nat) :
    Along p r.step n ↔ r.span ∣ n := by
  rw [along_iff]
  let xs := block (pos w blank) p.N p.p
  have eq : amount p = Residue.visits xs p.v := rfl
  change Residue.Preserves (amount p) r.step n ↔ _
  rw [eq]
  refine Residue.count_period disp.symm p.moves ?_ n
  intro t _ divides lt
  have test := List.all_eq_true.mp checked t (List.mem_range.mpr lt)
  rw [decide_eq_true divides,Bool.not_true,Bool.false_or] at test
  obtain ⟨q,mem,yes⟩ := List.any_eq_true.mp test
  obtain ⟨dvd,ne⟩ := of_decide_eq_true yes
  obtain ⟨a,c⟩ := seen q mem
  refine ⟨q.offset,q.site,b,dvd,?_⟩
  rw [← eq,a]
  exact fun same => ne (same.trans c)

def pending := Sample403.pending.filter fun t =>
  t.rule != "LRLRLRRLLLRLRRRR" && t.rule != "LLLLRLLLRRLRRLLL"

theorem remainder : pending.length = 18 ∧
    (pending.map fun t => t.probes.length).sum = 39 ∧
    (pending.all fun t => (Sample403.reduced t).check) = true := by decide +kernel

end AtlasFrontier.Sample418
