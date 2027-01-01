import PilotFortyEight.Plans

/-! The five exit times have five different residues modulo the sample
spacing. Within each resulting range of offsets the entire sequence of
demands is constant. This reduces 16,384 schedules to six rows. -/
namespace AtlasFrontier.PilotFortyEight
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false

def cuts := [3279,4290,5697,8322,13504,16384]
def bucket (d : Nat) :=
  if d ≤ 3279 then 3279 else if d ≤ 4290 then 4290 else if d ≤ 5697 then 5697
  else if d ≤ 8322 then 8322 else if d ≤ 13504 then 13504 else 16384

theorem bucket_mem (d : Nat) : bucket d ∈ cuts := by
  unfold bucket
  repeat' first | decide | split

theorem demand_eq {d : Nat} (hd : Offset d) (i : Nat) :
    ask (sample d i) = ask (sample (bucket d) i) := by
  unfold Offset at hd
  have eq (t : Nat) (ht : t ∈ [42693824,42700994,45173967,46178434,49911361]) :
      sample d i ≤ t ↔ sample (bucket d) i ≤ t := by
    simp at ht
    unfold sample bucket
    repeat' first | omega | split
  unfold ask
  simp only [eq 42693824 (by decide),eq 42700994 (by decide),eq 45173967 (by decide),
    eq 46178434 (by decide),eq 49911361 (by decide)]

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def row (s : Nat) : Counts :=
  if s = 3279 then ⟨46,1,151,61,228,25⟩ else if s = 4290 then ⟨46,1,150,62,228,25⟩
  else if s = 5697 then ⟨46,0,151,62,228,25⟩ else if s = 8322 then ⟨46,0,151,62,227,26⟩
  else if s = 13504 then ⟨46,0,151,61,228,26⟩ else ⟨45,1,151,61,228,26⟩

def expand (c : Counts) :=
  List.replicate c.a 899 ++ List.replicate c.b 930 ++ List.replicate c.c 961 ++
  List.replicate c.d 992 ++ List.replicate c.e 1024 ++ List.replicate c.f 1056

theorem finite_table : cuts.all (fun s =>
    decide ((endpoints s).map ask = expand (row s))) := by decide +kernel

theorem requests {d : Nat} (hd : Offset d) :
    (endpoints d).map ask = expand (row (bucket d)) := by
  have h := of_decide_eq_true (List.all_eq_true.mp finite_table _ (bucket_mem d))
  rw [← h]
  unfold endpoints
  rw [List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => demand_eq hd i

def weighted (s : Nat) (g : Nat → Nat) :=
  let c := row s
  c.a*g 899 + c.b*g 930 + c.c*g 961 + c.d*g 992 + c.e*g 1024 + c.f*g 1056

theorem cost_formula {d : Nat} (hd : Offset d) (g : Nat → Nat) :
    cost d (fun t => g (ask t)) = weighted (bucket d) g := by
  change ((endpoints d).map (g ∘ ask)).sum = _
  rw [← List.map_map,requests hd]
  simp only [expand,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate_nat,weighted]

end AtlasFrontier.PilotFortyEight
