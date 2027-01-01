import GainSeventyTwo.Threshold
import GainSeventyTwo.Layout
import GainSeventyTwo.Flux

/-! Reconstruct the departure history from a finite log. The six
right-turn probes lie one column farther east. Their zero phases
suffice here because the west neighbour is forbidden and the entire
column above has zero phase too. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open LLRRLLR GainTwentyFour.Columns GainForty.Records
open Itinerary (rank)
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
attribute [local irreducible] walk

def tally (xs : Log) (n : Nat) (z : Cell) :=
  (xs.filter fun e => decide (e.1 < n ∧ e.2 = z)).length

theorem tally_step {xs : Log} (no : xs.Nodup) (n : Nat) (z : Cell) :
    tally xs (n+1) z = if (n,z) ∈ xs then tally xs n z + 1 else tally xs n z := by
  induction xs with
  | nil => simp [tally]
  | cons e xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp no
    have next := ih b
    by_cases eq : (n,z) = e
    · subst e
      simp [tally,a] at next ⊢
      exact next
    have same : (e.1 < n+1 ∧ e.2 = z) ↔ (e.1 < n ∧ e.2 = z) := by
      constructor
      · rintro ⟨time,h⟩
        have ne : n ≠ e.1 := fun a => eq (Prod.ext a h.symm)
        exact ⟨by omega,h⟩
      exact fun h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩
    simp only [tally,List.filter_cons,decide_eq_true_eq,List.mem_cons,eq,false_or,same]
    unfold tally at next
    split <;> simp only [List.length_cons,next] <;> split <;> rfl

/-- The list need not be sorted. Its completeness and lack of duplicates
are sufficient for recovering every visit rank. -/
theorem tally_rank {xs : Log} {p : Nat → Cell} {N : Nat} {z : Cell} (no : xs.Nodup)
    (exactly : ∀ i, i < N → (p i = z ↔ (i,z) ∈ xs)) {n : Nat} (le : n ≤ N) :
    rank p z n = tally xs n z := by
  induction n with
  | zero =>
    have none : xs.filter (fun e => decide (e.1 < 0 ∧ e.2 = z)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a mem
      exact Nat.not_lt_zero _ (of_decide_eq_true (List.mem_filter.mp mem).2).1
    rw [rank,tally,none]
    rfl
  | succ n ih =>
    rw [rank,tally_step no,ih (by omega)]
    have iff := exactly n (by omega)
    by_cases e : p n = z
    · rw [ite_eq_left e.symm,ite_eq_left (iff.mp e)]
    rw [ite_eq_right (Ne.symm e),ite_eq_right (mt iff.mpr e)]

theorem unique : touches.Nodup ∧ touches.length = 37 ∧
    (touches.all fun e => decide (e.1 < 75497472 ∧ e.2 ∈ sample)) = true :=
  by decide +kernel

theorem all_guarded (a : Trail grid 75497472 at75497472) :
    Guarded allow grid w initial at75497472 75497472 := by
  refine ⟨a.scan.reaches,?_⟩
  rw [SparseReplay.start]
  intro i lt
  by_cases nw : (path i).1 ≤ -169 ∧ 90 ≤ (path i).2
  · have mem := (a.history i lt (path i) (Or.inl nw)).mp rfl
    have hit : path i ∈ sample := (of_decide_eq_true
      (List.all_eq_true.mp unique.2.2 _ mem)).2
    exact decide_eq_true (Or.inr (Or.inr ((sampled _).mp hit)))
  change allow (path i) = true
  simp only [allow,decide_eq_true_eq]
  omega

private theorem ray_zero (z : Cell) (x : z.1 = -168) (y : 94 ≤ z.2) : saved.symbols z = 0 := by
  have clear : GainFortyEight.empty saved (-168) 94 1 98 = true := by decide +kernel
  apply Classical.byContradiction
  intro nz
  have h : -200 ≤ z.1 ∧ z.1 < 200 ∧ -208 ≤ z.2 ∧ z.2 < 192 :=
    (Balance.fits_decode grid at75497472).1 z nz
  exact GainFortyEight.empty.off clear nz (by omega)

/-- Starting from the top of the certified frame, rule out hidden
cycles down to the first right-turn probe. -/
theorem stripe_zero (seg : Guarded allow grid w initial at75497472 75497472)
    (y : Int) (north : 94 ≤ y) : rank path (-168,y) 75497472 = 0 := by
  suffices aux : ∀ k : Nat, ∀ b : Int, 192 ≤ b+k → 94 ≤ b → rank path (-168,b) 75497472 = 0 from
    aux (192-y).toNat y (by omega) north
  intro k
  induction k with
  | zero =>
    intro b lo _
    apply GainSixtyFour.zero_rank
    intro i hi hit
    have inside : grid.Inside (path i) := seg.segment.from_blank.2 i hi
    rw [hit] at inside
    have h : b < 192 := inside.2.2.2
    omega
  | succ k ih =>
    intro b lo up
    let z : Cell := (-168,b)
    have above := ih (b+1) (by omega) (by omega)
    have side : rank path (-169,b) 75497472 = 0 := by
      apply GainSixtyFour.zero_rank
      intro i hi hit
      have ok : allow (path i) = true := seg.from_blank.2 i hi
      rw [hit] at ok
      have h := of_decide_eq_true ok
      unfold region at h
      omega
    have endPos : (walk w blank 75497472).cell = (2,-18) := by
      rw [seg.segment.from_blank.1]
      rfl
    have west : Flux.use w blank z .west 75497472 = 0 := by
      rw [Flux.same _ _ _ _ _ (by simp [z,blank]) (by simp [z,blank,neighbour])
        (by rw [endPos]; simp [z]) (by rw [endPos]; simp [z,neighbour])]
      have eq := (Flux.axes w blank (-169,b) 75497472).1
      change Flux.use w blank (-169,b) .east 75497472 = 0
      change rank (pos w blank) (-169,b) _ = 0 at side
      omega
    have topEdge : Flux.use w blank z .north 75497472 = 0 := by
      rw [Flux.same _ _ _ _ _ (by simp [z,blank]) (by simp [z,blank,neighbour])
        (by rw [endPos]; simp [z]) (by rw [endPos]; simp [z,neighbour])]
      have eq := (Flux.axes w blank (-168,b+1) 75497472).2
      change Flux.use w blank (-168,b+1) .south 75497472 = 0
      change rank (pos w blank) (-168,b+1) _ = 0 at above
      omega
    have mod : rank path z 75497472 % 7 = 0 := by
      have zero : ink w blank 75497472 z = 0 := by
        change (walk w blank 75497472).symbols z = _
        rw [seg.segment.from_blank.1]
        exact ray_zero z rfl up
      rw [Itinerary.ink_rank (X := path) (valid_blank w) (fun _ _ => rfl)] at zero
      change (0 + rank path z 75497472) % 7 = 0 at zero
      rwa [Nat.zero_add] at zero
    have turn := Flux.corner (valid_blank w) (by decide) west topEdge
    apply Classical.byContradiction
    intro nz
    change rank path z 75497472 ≠ 0 at nz
    change ∀ k, k < rank path z _ → _ at turn
    have conflict := (turn 0 (by omega)).trans (turn 2 (by omega)).symm
    exact (by decide : Rotor.left ≠ Rotor.right) conflict

theorem no_departure {p : Nat → Cell} {z : Cell} {n : Nat} (zero : rank p z n = 0) :
    ∀ i, i < n → p i ≠ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i lt
    rw [rank] at zero
    split at zero
    · omega
    next ne =>
      by_cases before : i < n
      · exact ih zero i before
      rw [show i=n by omega]
      exact Ne.symm ne

theorem exact_departures (a : Trail grid 75497472 at75497472)
    {i : Nat} (lt : i < 75497472) {z : Cell} (hz : z ∈ tests) :
    path i = z ↔ (i,z) ∈ touches := by
  rcases List.mem_append.mp hz with mem|mem
  · apply a.history i lt
    have h := (sampled z).mp mem
    unfold region at h
    exact Or.inl (by omega)
  have checked : stripe.all (fun p => decide (p.1 = -168 ∧ 94 ≤ p.2 ∧ p ∉ sample)) = true :=
    by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp checked z mem)
  have eq : z = (-168,z.2) := Prod.ext h.1 rfl
  constructor
  · intro hit
    exact False.elim (no_departure (stripe_zero (all_guarded a) _ h.2.1) i lt (hit.trans eq))
  intro logged
  exact False.elim (h.2.2 (of_decide_eq_true (List.all_eq_true.mp unique.2.2 _ logged)).2)

theorem summaries :
    (tests.map (tally touches 75497472)).sum = 37 ∧
    (tests.filter (fun z => decide (0 < tally touches 75497472 z))).length = 12 ∧
    (tests.filter (fun z => decide (0 < tally touches 75497472 z ∧
      tally touches 75497472 z % 7 = 0))) = [(-170,90),(-169,90)] :=
  by decide +kernel

end AtlasFrontier.GainSeventyTwo
