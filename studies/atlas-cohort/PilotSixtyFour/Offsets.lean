import PilotSixtyFour.Plans
import PilotSixtyFour.OneOmission

/-! The three landing residues cut the 16,384 possible offsets into
four ranges. Within each range the complete sequence of demands agrees. -/
namespace AtlasFrontier.PilotSixtyFour
open ThreeLevels (fee)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

def cuts := [3164,11874,12693,16384]
def bucket (d : Nat) := if d ≤ 3164 then 3164 else if d ≤ 11874 then 11874
  else if d ≤ 12693 then 12693 else 16384

theorem bucket_mem (d : Nat) : bucket d ∈ cuts := by
  unfold bucket
  repeat' first | decide | split

theorem demand_eq {d : Nat} (hd : Offset d) (i : Nat) :
    ask (sample d i) = ask (sample (bucket d) i) := by
  unfold Offset at hd
  have eq (t : Nat) (ht : t ∈ [59485794,62894485,63229020]) :
      sample d i ≤ t ↔ sample (bucket d) i ≤ t := by
    simp at ht
    unfold sample bucket
    repeat' first | omega | split
  unfold ask
  simp only [eq 59485794 (by decide),eq 62894485 (by decide),eq 63229020 (by decide)]

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def row (s : Nat) : Counts :=
  if s = 3164 then ⟨47,208,21,236⟩ else if s = 11874 then ⟨47,208,20,237⟩
  else if s = 12693 then ⟨46,209,20,237⟩ else ⟨46,208,21,237⟩

def expand (c : Counts) :=
  List.replicate c.a 1122 ++ List.replicate c.b 1156 ++
  List.replicate c.c 1190 ++ List.replicate c.d 1225

theorem finite_table : cuts.all (fun s => decide
    ((endpoints s).map ask = expand (row s) ∧
     fee (endpoints s) ask 1122 1156 = (row s).a*34 ∧
     fee (endpoints s) ask 1156 1190 = (row s).b*34 ∧
     fee (endpoints s) ask 1190 1225 = (row s).c*35)) := by decide +kernel

theorem same {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = (endpoints (bucket d)).map ask := by
  unfold endpoints
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => demand_eq hd i

theorem requests {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = expand (row (bucket d)) :=
  (same hd).trans (of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))).1

theorem fees {d : Nat} (hd : Offset d) :
    fee (endpoints d) ask 1122 1156 = (row (bucket d)).a*34 ∧
    fee (endpoints d) ask 1156 1190 = (row (bucket d)).b*34 ∧
    fee (endpoints d) ask 1190 1225 = (row (bucket d)).c*35 := by
  have count (x : Nat) : (endpoints d).countP (fun t => ask t == x) =
      (endpoints (bucket d)).countP (fun t => ask t == x) := by
    have eq := congrArg (List.countP (fun y => y == x)) (same hd)
    simpa only [List.countP_map,Function.comp_def] using eq
  unfold fee
  rw [count 1122,count 1156,count 1190]
  exact (of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))).2

def weighted (s : Nat) (g : Nat → Nat) :=
  let c := row s
  c.a*g 1122 + c.b*g 1156 + c.c*g 1190 + c.d*g 1225

theorem cost_formula {d : Nat} (hd : Offset d) (g : Nat → Nat) :
    cost d (fun t => g (ask t)) = weighted (bucket d) g := by
  change ((endpoints d).map (g ∘ ask)).sum = _
  rw [← List.map_map,requests hd]
  simp only [expand,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate_nat,weighted]

end AtlasFrontier.PilotSixtyFour
