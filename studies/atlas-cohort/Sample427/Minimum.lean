import Sample418.Length
import TurmiteInterop.ComparisonCost

/-! All 18 proposals use the fewest arithmetic comparisons allowed by
the length test. Only the first two receive new blank proofs here.
The arithmetic optimum says nothing about the number of board cells. -/
namespace AtlasFrontier.Sample427
open TurmiteInterop.Itinerary.Residue Sample418
open TurmiteInterop Short2000.Triple
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def prices := byLength.map fun r => (r.1, maxima r.2.span r.1)

def sharp (p : Nat) (r : Trial) : Bool :=
  let offsets := r.probes.map fun x => x.offset
  let shifts := maxima r.span p
  decide (shifts.length = offsets.length ∧ shifts ⊆ offsets.map (Nat.gcd r.span))

theorem all_minima : (byLength.all fun e => sharp e.1 e.2) = true ∧
    prices.length = 18 ∧ (prices.map fun e => e.2.length).sum = 22 ∧
    (prices.filter fun e => e.2.length == 2).map Prod.fst = [6264,3984,1769928,20776] ∧
    (prices.all fun e => e.2.length == 1 || e.2.length == 2) = true := by decide +kernel

theorem minimal {p : Nat} {r : Trial} (mem : (p,r) ∈ byLength) :
    Covers r.span p (r.probes.map fun x => x.offset) ∧
    ∀ ks, Covers r.span p ks → r.probes.length ≤ ks.length := by
  have ok : sharp p r = true := List.all_eq_true.mp all_minima.1 _ mem
  simp only [sharp,decide_eq_true_eq,List.length_map] at ok
  exact ⟨covers_iff.mpr ok.2,fun ks h => ok.1 ▸ (optimal r.span p).2 ks h⟩

/-- P = 0 disables the length filter since every d divides t*0.
This is a cost comparison, not a block with zero departures. -/
theorem without_length :
    (proposals.all fun r => sharp 0 r) = true ∧
    (proposals.map fun r => (maxima r.span 0).length).sum = 39 ∧
    proposals.map (fun r => (r.rule,r.span,r.step)) =
      byLength.map (fun r => (r.2.rule,r.2.span,r.2.step)) := by decide +kernel

theorem original_minimal {r : Trial} (mem : r ∈ proposals) :
    Covers r.span 0 (r.probes.map fun x => x.offset) ∧
    ∀ ks, Covers r.span 0 ks → r.probes.length ≤ ks.length := by
  have ok : sharp 0 r = true := List.all_eq_true.mp without_length.1 _ mem
  simp only [sharp,decide_eq_true_eq,List.length_map] at ok
  exact ⟨covers_iff.mpr ok.2,fun ks h => ok.1 ▸ (optimal r.span 0).2 ks h⟩

end AtlasFrontier.Sample427
