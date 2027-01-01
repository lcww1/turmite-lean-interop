import Ten.Meaning

/-! Expand the interval totals into sums over actual offsets. -/
namespace AtlasFrontier.Ten
open TurmiteLean
set_option autoImplicit false

private theorem sum_blocks (f : Nat → Nat) (g : Slice → Nat)
    {xs : List Slice} (h : ∀ s ∈ xs, ∀ i ∈ s.times, f i = g s) :
    ((xs.flatMap Slice.times).map f).sum = (xs.map fun s => s.times.length * g s).sum := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    have rep := List.map_eq_replicate_iff.mpr (h s List.mem_cons_self)
    rw [List.flatMap_cons,List.map_append,List.sum_append,rep,List.sum_replicate_nat,
        ih (fun t mem => h _ (List.mem_cons_of_mem _ mem)),List.map_cons,List.sum_cons]

theorem sum_offsets (f : List Nat → Counts → Nat) :
    ((List.range 3096).map fun i => f (live i) (measure (box i) (live i))).sum =
      weighted (fun s => f s.ms s.data) := by
  rw [← coverage]
  apply sum_blocks
  intro s mem i hin
  obtain ⟨a,b,_⟩ := Slice.correct (List.all_eq_true.mp verified_census s mem) hin
  rw [b,a]

/-- All starts with an interruption are below 3096 by ended. For each
start sum over multipliers, counting each physical site once per test. -/
theorem literal_total :
    ((List.range 3096).map fun i =>
      ((live i).map fun m => (sites (box i) m).length).sum).sum = 359434 := by
  have eq := (sum_offsets (fun _ c => c.sizes.sum)).trans volumes.2.1
  simpa only [measure,sites,List.length_map,List.map_map,Function.comp_def] using eq

theorem empty_total :
    ((List.range 3096).filter fun i => decide (emptyAt i)).length = 764 := by
  decide +kernel

/-- The tally includes all positions in every shifted box, without
counting a site more than once within one lag. -/
theorem volume_at_peak :
    ((List.range' 2674 78).map fun i =>
      ((live i).map fun m => (sites (box i) m).length).sum).sum = 9126 := by
  have each : ∀ i ∈ List.range' 2674 78,
      ((live i).map fun m => (sites (box i) m).length).sum = 117 := by
    intro i mem
    obtain ⟨a,l,rfl⟩ := List.mem_range'.mp mem
    have info := (peak_groups (i:=2674+1*a) (by unfold window;omega)).2.2
    simp only [measure,List.map_map,Function.comp_def] at info
    simp only [sites,List.length_map]
    omega
  rw [List.map_eq_replicate_iff.mpr each,List.sum_replicate_nat,List.length_range']


theorem distinct_shared (i : Nat) : (shared (box i) (live i)).Nodup := by
  unfold shared
  cases live i with
  | nil => exact List.nodup_nil
  | cons m ms => exact List.Pairwise.filter _ (distinct_sites i m)

theorem overlap_total :
    ((List.range 3096).map fun i => if 2 ≤ (live i).length then
      ((live i).map fun m => (sites (box i) m).length).sum else 0).sum = 358662 := by
  have eq := (sum_offsets (fun ms c => if 2 ≤ ms.length then c.sizes.sum else 0)).trans
    volumes.2.2.2.2.2.1
  simpa only [measure,sites,List.length_map,List.map_map,Function.comp_def] using eq

/-- This counts starts. The peak has 780 lag–start tests, a different count. -/
theorem singleton_total :
    ((List.range 3096).map fun i => if 2 ≤ (live i).length then
      if (shared (box i) (live i)).length = 1 then 1 else 0 else 0).sum = 780 :=
  (sum_offsets (fun ms c => if 2 ≤ ms.length then
    if c.common.length = 1 then 1 else 0 else 0)).trans volumes.2.2.2.2.2.2.2.1

end AtlasFrontier.Ten
