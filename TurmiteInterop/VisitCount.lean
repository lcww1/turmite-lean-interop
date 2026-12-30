module

public import TurmiteInterop.RotationTest

/-!
# Counting all visits from a single translating block

Jillhewar's chronological grouping and McNamara's multicolour treatment
use the whole displacement, including any common factor (see NOTICE.md).
Here a bijection with block phases gives exact counts on the actual walk.
Neither the finite prefix nor the initial tape is assumed blank.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

/-- Signed copy index along a nonzero component of the displacement. -/
def copyIndex (v z : Cell) : Int :=
  if v.1 = 0 then z.2 / v.2 else z.1 / v.1

/-- Canonical representative modulo integer multiples of the full drift. -/
def driftKey (v z : Cell) : Cell :=
  let q := copyIndex v z
  (z.1 - q*v.1, z.2 - q*v.2)

theorem copyIndex_shift {v : Cell} (hv : v ≠ (0,0)) (z : Cell) (q : Nat) :
    copyIndex v (shift (scale v q) z) = copyIndex v z + q := by
  by_cases e : v.1 = 0
  · have f : v.2 ≠ 0 := fun h => hv (Prod.ext e h)
    simp [copyIndex,e,scale,shift,Int.add_mul_ediv_right _ _ f]
  · simp [copyIndex,e,scale,shift,Int.add_mul_ediv_right _ _ e]

theorem driftKey_shift {v : Cell} (hv : v ≠ (0,0)) (z : Cell) (q : Nat) :
    driftKey v (shift (scale v q) z) = driftKey v z := by
  simp only [driftKey,copyIndex_shift hv,Int.add_mul]
  apply Prod.ext <;> simp only [shift,scale] <;> omega

theorem key_index_inj {v a b : Cell}
    (key : driftKey v a = driftKey v b) (idx : copyIndex v a = copyIndex v b) :
    a = b := by
  simp only [driftKey,idx,Prod.mk.injEq] at key
  exact Prod.ext (by omega) (by omega)

/-- The p departure sites from N, including duplicates, latest first.
This order matches the historical TurmiteLean certificate. -/
def block (X : Nat → Cell) (N p : Nat) : List Cell :=
  ((List.range p).map fun i => X (N+i)).reverse

theorem block_succ (X : Nat → Cell) (N p : Nat) :
    block X N (p+1) = X (N+p) :: block X N p := by
  simp [block,List.range_succ]

theorem rank_filter (X : Nat → Cell) (z : Cell) (n : Nat) :
    rank X z n = ((List.range n).filter fun u => X u == z).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases e : X n = z
    · simp [rank,List.range_succ,ih,e]
    · simp [rank,List.range_succ,ih,e,Ne.symm e]

theorem occurs_rank {X : Nat → Cell} {z : Cell} {u j : Nat}
    (lt : j < rank X z u) : ∃ t, X t = z ∧ rank X z t = j := by
  induction u with
  | zero => simp [rank] at lt
  | succ u ih =>
    rw [rank] at lt
    split at lt
    next e =>
      by_cases eq : rank X z u = j
      · exact ⟨u,e.symm,eq⟩
      · exact ih (by omega)
    next => exact ih lt

namespace Plan
variable {w : Word} {s : State} (h : Plan w s) {K t u i : Nat}

def keys : List Cell := (block (pos w s) h.N h.p).map (driftKey h.v)

def phase (u : Nat) := (u-h.N)%h.p

theorem phase_lt (u : Nat) : h.phase u < h.p := Nat.mod_lt _ h.positive

theorem phase_of_block (hi : i < h.p) (q : Nat) :
    h.phase (h.N+i+h.p*q) = i := by
  unfold phase
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem decompose (hu : h.N ≤ u) :
    u = h.N+h.phase u+h.p*((u-h.N)/h.p) := by
  unfold phase
  have := Nat.mod_add_div (u-h.N) h.p
  omega

theorem key_at (hu : h.N ≤ u) :
    driftKey h.v (pos w s u) = driftKey h.v (pos w s (h.N+h.phase u)) := by
  conv => lhs; rw [h.decompose hu, iterate h.tr _ _ (by omega),driftKey_shift h.moves]

theorem index_at (hu : h.N ≤ u) :
    copyIndex h.v (pos w s u) =
      copyIndex h.v (pos w s (h.N+h.phase u)) + ↑((u-h.N)/h.p) := by
  conv => lhs; rw [h.decompose hu, iterate h.tr _ _ (by omega),copyIndex_shift h.moves]

theorem phase_inj (ht : h.N ≤ t) (hu : h.N ≤ u)
    (hit : pos w s t = pos w s u) (ph : h.phase t = h.phase u) : t = u := by
  have eq := h.index_at ht
  rw [hit,h.index_at hu,ph] at eq
  have d : (u-h.N)/h.p = (t-h.N)/h.p := by omega
  exact (h.decompose ht).trans (by rw [ph, ← d, ← h.decompose hu])

/-- Every matching phase occurs. If its initial representative lay ahead
of this site, a later copy of the site would meet the forbidden prefix. -/
theorem phase_hit (c : h.Clear K) (ht : K ≤ t) (hi : i < h.p)
    (e : driftKey h.v (pos w s (h.N+i)) = driftKey h.v (pos w s t)) :
    ∃ u, pos w s u = pos w s t ∧ h.phase u = i := by
  let a := copyIndex h.v (pos w s (h.N+i))
  let b := copyIndex h.v (pos w s t)
  have low := c.1
  by_cases order : a ≤ b
  · let q := (b-a).toNat
    refine ⟨h.N+i+h.p*q,?_,h.phase_of_block hi q⟩
    rw [iterate h.tr q _ (by omega)]
    apply key_index_inj (v := h.v)
    · rwa [driftKey_shift h.moves]
    · rw [copyIndex_shift h.moves]
      change a + ↑q = b
      unfold q
      omega
  · let q := (a-b).toNat
    exfalso
    apply c.2 (t+h.p*q) (by omega) (h.N+i) (by omega)
    rw [iterate h.tr q _ (by omega)]
    apply key_index_inj (v := h.v)
    · rwa [driftKey_shift h.moves]
    · rw [copyIndex_shift h.moves]
      change a = b + ↑q
      unfold q
      omega

/-- At a late site every member of its drift group contributes exactly one
departure. The left side counts the entire history, including the transient. -/
theorem visit_count (c : h.Clear K) (ht : K ≤ t) :
    rank (pos w s) (pos w s t) (t + horizon h.p h.v + 1) =
      h.keys.count (driftKey h.v (pos w s t)) := by
  let z := pos w s t
  let stop := t + horizon h.p h.v + 1
  let visits := (List.range stop).filter fun u => pos w s u == z
  let group := (List.range h.p).filter fun i =>
    driftKey h.v (pos w s (h.N+i)) == driftKey h.v z
  have low := c.1
  have later : ∀ u, pos w s u = z → h.N ≤ u := by
    intro u e
    exact Nat.le_of_not_lt fun early => c.2 t ht u (by omega) e
  have finite : ∀ u, pos w s u = z → u < stop := by
    intro u e
    by_cases le : t ≤ u
    · exact Nat.lt_succ_of_le (return_lag h.tr h.positive h.moves (by omega) le e)
    · unfold stop; omega
  have mem : ∀ u, u ∈ visits ↔ pos w s u = z := by
    intro u
    simp only [visits,List.mem_filter,List.mem_range,beq_iff_eq]
    exact ⟨And.right,fun e => ⟨finite u e,e⟩⟩
  have nd : (visits.map h.phase).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.Pairwise.filter _ List.nodup_range).imp_of_mem
    intro a b ma mb ne eq
    have ha := (mem a).mp ma
    have hb := (mem b).mp mb
    exact ne (h.phase_inj (later a ha) (later b hb) (ha.trans hb.symm) eq)
  have perm : (visits.map h.phase).Perm group := by
    apply (List.perm_ext_iff_of_nodup nd (List.Pairwise.filter _ List.nodup_range)).mpr
    intro i
    simp only [List.mem_map,mem,List.mem_filter,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨u,e,rfl⟩
      refine ⟨h.phase_lt _,?_⟩
      rw [← h.key_at (later u e), e]
    · exact fun hit => h.phase_hit c ht hit.1 hit.2
  have eq := perm.length_eq
  rw [List.length_map] at eq
  rw [rank_filter]
  unfold keys block
  rw [List.map_reverse,List.count_reverse,List.count_eq_countP,
      List.countP_map,List.countP_map,List.countP_eq_length_filter]
  exact eq

theorem rank_lt_count (c : h.Clear K) (ht : K ≤ t)
    (hit : pos w s u = pos w s t) :
    rank (pos w s) (pos w s t) u < h.keys.count (driftKey h.v (pos w s t)) := by
  have low := c.1
  have bound : u ≤ t + horizon h.p h.v := by
    by_cases le : t ≤ u
    · exact return_lag h.tr h.positive h.moves (by omega) le hit
    · omega
  rw [← h.visit_count c ht]
  generalize t + horizon h.p h.v = n at *
  induction bound with
  | refl => rw [rank, ite_eq_left hit.symm]; omega
  | step _ ih =>
    rw [rank]; split <;> omega

end Plan

/-- A finite minimum-multiplicity certificate. Empty blocks never pass. -/
def checkMinimum (xs : List Cell) (m : Nat) : Bool :=
  xs.all (fun x => m ≤ xs.count x) && xs.any (fun x => xs.count x == m)

theorem checkMinimum_iff {xs : List Cell} {m : Nat} :
    checkMinimum xs m = true ↔
      (∀ x ∈ xs, m ≤ xs.count x) ∧ ∃ x ∈ xs, xs.count x = m := by
  simp [checkMinimum,List.all_eq_true,List.any_eq_true]

namespace Plan
variable {w : Word} {s : State} (h : Plan w s) {K m : Nat}

/-- Each key occurs within any p consecutive tail steps. -/
theorem mem_keys {x : Cell} (hK : h.N ≤ K) :
    x ∈ h.keys ↔ ∃ t, K ≤ t ∧ t < K+h.p ∧ driftKey h.v (pos w s t) = x := by
  have positive := h.positive
  simp only [keys,block,List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    let q := (K+h.p-1-(h.N+i))/h.p
    have bounds : K ≤ h.N+i+h.p*q ∧ h.N+i+h.p*q < K+h.p := by
      have a := Nat.mod_add_div (K+h.p-1-(h.N+i)) h.p
      have b := Nat.mod_lt (K+h.p-1-(h.N+i)) positive
      unfold q
      omega
    refine ⟨_,bounds.1,bounds.2,?_⟩
    rw [iterate h.tr q _ (by omega), driftKey_shift h.moves]
  · rintro ⟨t,ht,_,rfl⟩
    exact ⟨_,⟨h.phase t,h.phase_lt _,rfl⟩,(h.key_at (by omega)).symm⟩

/-- Main interface. Evaluate on the first certified block at N, even if
that block still overlaps the transient. K can be any cleared cut. -/
theorem minimum_of_check (c : h.Clear K) (ok : checkMinimum h.keys m = true) :
    h.MinimumVisits K m := by
  have low := Nat.le_of_lt c.1
  obtain ⟨lower,x,mem,eq⟩ := checkMinimum_iff.mp ok
  obtain ⟨t,ht,stop,rfl⟩ := (h.mem_keys low).mp mem
  constructor
  · intro u hu up j hj
    have bound := lower _ ((h.mem_keys low).mpr ⟨u,hu,up,rfl⟩)
    rw [← h.visit_count c hu] at bound
    exact occurs_rank (Nat.lt_of_lt_of_le hj bound)
  · refine ⟨t,ht,stop,fun u hit => ?_⟩
    rw [← eq]
    exact h.rank_lt_count c ht hit

end Plan
end TurmiteInterop.Itinerary

namespace TurmiteInterop.Itinerary

/-- A faster certificate when a specific least-visited group is known.
For a singleton there is no need to count the other groups. -/
def checkAt (xs : List Cell) (m : Nat) (key : Cell) : Bool :=
  decide (0 < m) && (xs.count key == m) &&
    (m == 1 || xs.all (fun x => m ≤ xs.count x))

theorem checkAt_sound {xs : List Cell} {m : Nat} {key : Cell}
    (ok : checkAt xs m key = true) : checkMinimum xs m = true := by
  simp only [checkAt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨pos,eq⟩,lo⟩ := ok
  apply checkMinimum_iff.mpr
  refine ⟨?_,key,List.count_pos_iff.mp (eq.symm ▸ pos : 0 < xs.count key),eq⟩
  rcases lo with rfl | lo
  · exact fun _ mem => List.count_pos_iff.mpr mem
  · exact lo

end TurmiteInterop.Itinerary
