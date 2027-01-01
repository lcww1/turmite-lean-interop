import PilotSeventyTwo.Plans
import PilotSixtyFour.OneOmission
import PilotSeventyTwo.TwoCapacities

/-! The three landing residues cut the 16,384 possible offsets into
four ranges. Within each range the complete sequence of demands agrees. -/
namespace AtlasFrontier.PilotSeventyTwo
open ThreeLevels (fee)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def cuts := [4339,12949,13976,16384]
def bucket (d : Nat) := if d ≤ 4339 then 4339 else if d ≤ 12949 then 12949
  else if d ≤ 13976 then 13976 else 16384

theorem bucket_mem (d : Nat) : bucket d ∈ cuts := by
  unfold bucket
  repeat' first | decide | split

theorem demand_eq {d : Nat} (hd : Offset d) (i : Nat) :
    ask (sample d i) = ask (sample (bucket d) i) := by
  unfold Offset at hd
  have eq (t : Nat) (ht : t ∈ [72700147,73676440,75281045]) :
      sample d i ≤ t ↔ sample (bucket d) i ≤ t := by
    simp at ht
    unfold sample bucket
    repeat' first | omega | split
  unfold ask
  simp only [eq 72700147 (by decide),eq 73676440 (by decide),eq 75281045 (by decide)]

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def row (s : Nat) : Counts :=
  if s = 4339 then ⟨342,59,98,13⟩ else if s = 12949 then ⟨341,60,98,13⟩
  else if s = 13976 then ⟨341,60,97,14⟩ else ⟨341,59,98,14⟩

def expand (c : Counts) :=
  List.replicate c.a 1225 ++ List.replicate c.b 1260 ++
  List.replicate c.c 1296 ++ List.replicate c.d 1332

theorem finite_table : cuts.all (fun s => decide
    ((endpoints s).map ask = expand (row s) ∧
     fee (endpoints s) ask 1225 1260 = (row s).a*35 ∧
     fee (endpoints s) ask 1260 1296 = (row s).b*36 ∧
     fee (endpoints s) ask 1296 1332 = (row s).c*36)) := by decide +kernel

theorem same {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = (endpoints (bucket d)).map ask := by
  unfold endpoints
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => demand_eq hd i

theorem requests {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = expand (row (bucket d)) :=
  (same hd).trans (of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))).1

theorem fees {d : Nat} (hd : Offset d) :
    fee (endpoints d) ask 1225 1260 = (row (bucket d)).a*35 ∧
    fee (endpoints d) ask 1260 1296 = (row (bucket d)).b*36 ∧
    fee (endpoints d) ask 1296 1332 = (row (bucket d)).c*36 := by
  have count (x : Nat) : (endpoints d).countP (fun t => ask t == x) =
      (endpoints (bucket d)).countP (fun t => ask t == x) := by
    have eq := congrArg (List.countP (fun y => y == x)) (same hd)
    simpa only [List.countP_map,Function.comp_def] using eq
  unfold fee
  rw [count 1225,count 1260,count 1296]
  exact (of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))).2

def weighted (s : Nat) (g : Nat → Nat) :=
  let c := row s
  c.a*g 1225 + c.b*g 1260 + c.c*g 1296 + c.d*g 1332

theorem cost_formula {d : Nat} (hd : Offset d) (g : Nat → Nat) :
    cost d (fun t => g (ask t)) = weighted (bucket d) g := by
  change ((endpoints d).map (g ∘ ask)).sum = _
  rw [← List.map_map,requests hd]
  simp only [expand,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate_nat,weighted]

end AtlasFrontier.PilotSeventyTwo
