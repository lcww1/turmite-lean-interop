import Ten.Waiting

/-!
# Common witnesses including initial waits

On the translating tail only 242 offsets have waiting tests and no
interruptions. For those offsets we can either exhibit two disjoint
witness sets or prove that the only failures are the final unbounded band.
-/
namespace AtlasFrontier.Ten
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRRRLLRLRLLLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def noSingleCell (i : Nat) : Prop :=
  i < 172 ∨ (266 ≤ i ∧ i < 344) ∨ (688 ≤ i ∧ i < 1204) ∨
  (1232 ≤ i ∧ i < 1298) ∨ (1404 ≤ i ∧ i < 1470) ∨ (1576 ≤ i ∧ i < 1642)

instance (i : Nat) : Decidable (noSingleCell i) := by unfold noSingleCell;infer_instance

theorem waiting_only {i : Nat} (hi : i < 3096) :
    (live i = [] ↔ i < 28 ∨ (688 ≤ i ∧ i < 716) ∨
      (2754 ≤ i ∧ i < 2846) ∨ (2924 ≤ i ∧ i < 3018)) ∧
    (live i ≠ [] → shared (box i) (live i) = [] → 2 ≤ (live i).length) := by
  have check : (census.all fun s => s.times.all fun t =>
    decide ((s.ms = [] ↔ t < 28 ∨ (688 ≤ t ∧ t < 716) ∨
      (2754 ≤ t ∧ t < 2846) ∨ (2924 ≤ t ∧ t < 3018)) ∧
     (s.ms ≠ [] → s.data.common = [] → 2 ≤ s.ms.length))) = true := by decide +kernel
  obtain ⟨s,mem,t,e,data,_⟩ := locate hi
  have same : shared (box i) (live i) = s.data.common := congrArg Counts.common data
  rw [same,e]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check s mem) i t)

theorem disjoint_waits {i : Nat} (h : i < 28 ∨ (688 ≤ i ∧ i < 716)) :
    ¬ ∃ z, EveryFailure i z := by
  have both {m n : Nat} (a : 0 < m) (b : 0 < n)
      (u : i < initialWait m) (v : i < initialWait n)
      (clear : shared (box i) [m,n] = []) : ¬ ∃ z, EveryFailure i z := by
    rintro ⟨z,all⟩
    have seen {k : Nat} (p : 0 < k) (e : i < initialWait k) : z ∈ sites (box i) k :=
      (unequal_iff solver seg9620165 p z).mp
        (all k p (fun ok => Nat.not_le_of_lt e ((multiples i k p).mp ok).1))
    have mem : z ∈ shared (box i) [m,n] := by
      unfold shared
      rw [intersect_iff (by simp)]
      simp [seen a u,seen b v]
    simp [clear] at mem
  rcases h with early | later
  · apply both (m:=3) (n:=5) (by decide) (by decide)
    · change i < 172;omega
    · change i < 688;omega
    have e : box i = (101,-89) ∨ box i = (102,-89) := by
      simp only [box,column,height,Prod.mk.injEq]
      split <;> split <;> (try split) <;> omega
    rcases e with e|e <;> rw [e] <;> decide +kernel
  apply both (m:=9) (n:=15) (by decide) (by decide)
  · change i < 1204;omega
  · change i < 2754;omega
  have e : box i = (109,-81) ∨ box i = (110,-81) := by
    simp only [box,column,height,Prod.mk.injEq]
    split <;> split <;> (try split) <;> omega
  rcases e with e|e <;> rw [e] <;> decide +kernel

theorem final_waits {i : Nat} (h : (2754 ≤ i ∧ i < 2846) ∨ (2924 ≤ i ∧ i < 3018)) :
    ∃ z, EveryFailure i z := by
  have quiet := (waiting_only (i:=i) (by omega)).1.mpr (Or.inr (Or.inr h))
  have one {z : Cell} (mark : ink z ≠ 0) (diag : z.1-z.2 ≤ 187)
      (west : (box i).1 ≤ z.1) (east : z.1 ≤ 136) (north : z.2 ≤ top (box i) 25) :
      EveryFailure i z := by
    intro m pos fails
    have lo : 25 ≤ m := by
      apply Nat.le_of_not_lt
      intro less
      have small : ((List.range 25).all fun k => decide (0 < k → initialWait k ≤ 2754)) = true :=
        by decide +kernel
      have bd := of_decide_eq_true (List.all_eq_true.mp small m (List.mem_range.mpr less)) pos
      apply fails
      refine (multiples i m pos).mpr ⟨by omega,?_⟩
      cases e : TurmiteInterop.Interruptions.contains (pauses m) i with
      | false => rfl
      | true =>
        have mem := (listed i m).mpr ⟨pos,e⟩
        simp [quiet] at mem
    have zero : ink (next m z) = 0 := by
      apply after_frame
      have := columns i
      change 136 < z.1 + 1*((m:Int)*2)
      omega
    have high : z.2 ≤ top (box i) m := by unfold top at north ⊢;omega
    refine ⟨0,ink z,0,(literal pos solver seg9620165 z).mpr ⟨(mem_pairs pos z).mpr ?_,rfl,zero⟩⟩
    simp only [hits,List.mem_filter,mem_triangle,bne_iff_ne,Nat.zero_mul,Int.natCast_zero,
      Int.zero_mul,Int.add_zero,zero]
    exact ⟨⟨west,east,high,diag⟩,mark⟩
  rcases h with first|second
  · refine ⟨(134,-9),one (by decide +kernel) (by decide) ?_ (by decide) ?_⟩
    · simp only [box,column];split <;> omega
    · simp only [box,height,top];split <;> (try split) <;> omega
  refine ⟨(136,-7),one (by decide +kernel) (by decide) ?_ (by decide) ?_⟩
  · simp only [box,column];split <;> omega
  · simp only [box,height,top];split <;> (try split) <;> omega

/-- The six windows with no common witness, including initial waits.
From offset 3096 every multiple passes, so EveryFailure is vacuous. -/
theorem all_failures (i : Nat) : (¬ ∃ z, EveryFailure i z) ↔ noSingleCell i := by
  by_cases late : 3096 ≤ i
  · have g := (all_multiples (9620165+i)).mpr (by omega)
    exact iff_of_false (fun h => h ⟨(0,0),fun m pos no => (no (g _ pos)).elim⟩)
      (by unfold noSingleCell;omega)
  obtain ⟨quiet,single⟩ := waiting_only (i:=i) (by omega)
  by_cases eq : live i = []
  · rcases (quiet.mp eq) with early|mid|first|second
    · exact iff_of_true (disjoint_waits (.inl early)) (by unfold noSingleCell;omega)
    · exact iff_of_true (disjoint_waits (.inr mid)) (by unfold noSingleCell;omega)
    · exact iff_of_false (fun h => h (final_waits (.inl first))) (by unfold noSingleCell;omega)
    · exact iff_of_false (fun h => h (final_waits (.inr second))) (by unfold noSingleCell;omega)
  have missing : (¬ ∃ z, Common i z) ↔ emptyAt i := by
    rw [← AtlasFrontier.Ten.missing solver seg9620165 i]
    refine ⟨fun h => ⟨single eq ?_,h⟩,And.right⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
    exact h ⟨z,(common_iff solver seg9620165 eq z).mpr hz⟩
  simp only [every_failure_iff eq,exists_and_left]
  by_cases yes : 172 ≤ i
  · rw [and_iff_right yes,missing]
    have exclude := mt quiet.mpr eq
    unfold noSingleCell emptyAt
    omega
  exact iff_of_true (fun a => yes a.1) (Or.inl (by omega))

theorem no_cell_count :
    ((List.range 3096).filter fun i => decide (noSingleCell i)).length = 964 := by
  decide +kernel

end AtlasFrontier.Ten
