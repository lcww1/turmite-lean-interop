import Sample403.Eight
import Short2500.Trial

/-! How much information is needed for the unresolved count tests?
The finite arithmetic is unconditional. The period theorem still
requires the indicated residues on an actual translating walk. -/
namespace AtlasFrontier.Sample403
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- The two added count probes discharge two distinct conditional
cases in the 85-row count comparison. The other seven screen cases
use the separate endpoint argument. -/
def pending := Short2500.remaining.filter fun t => t.rule != test420.rule

theorem update :
    test420 ∈ Short2500.remaining ∧ pending.length = 20 ∧
    test420.rule = "LLRLRRLLRLLLLLL" ∧
    (trials.all fun t => linked.contains t.rule || t.rule == Short2500.probe.rule ||
      t.rule == test420.rule || (pending.map Trial.rule).contains t.rule) = true := by
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.getElem_mem _,by decide +kernel⟩,
    by decide +kernel⟩,by decide +kernel⟩

def reduced (t : Trial) : Trial :=
  {t with probes := t.probes.map fun q =>
    {q with before := q.before % t.rule.length, after := q.after % t.rule.length}}

/-- All 42 pairs still distinguish their classes even after reduction.
Five pairs include a proposed count at or beyond a full turn-word cycle. -/
theorem screen_residues :
    (pending.map fun t => t.probes.length).sum = 42 ∧
    (pending.map fun t => t.probes.countP fun q =>
      decide (t.rule.length ≤ q.before ∨ t.rule.length ≤ q.after)).sum = 5 ∧
    (pending.all fun t => (reduced t).check &&
      t.probes.all fun q => decide (q.before % t.rule.length ≠ q.after % t.rule.length)) = true := by
  decide +kernel

theorem sufficient {w : Word} {p : Plan w blank} {t : Trial} (mem : t ∈ pending)
    (length : w.turns.length = t.rule.length) (disp : p.v = scale t.step t.span)
    (seen : ∀ q ∈ t.probes, amount p q.site % w.turns.length = q.before % w.turns.length ∧
      amount p (move t.step q.offset q.site) % w.turns.length = q.after % w.turns.length)
    (n : Nat) : Along p t.step n ↔ t.span ∣ n := by
  have good := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp screen_residues.2.2 t mem)).1
  refine by_residues (r:=reduced t) disp good w.turns.length ?_ n
  intro q h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  simpa only [length,reduced] using seen _ ha

end AtlasFrontier.Sample403
