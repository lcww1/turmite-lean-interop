import Mega100.Contacts

/-! Count whole-history visits on the actual blank path. The first departure
that stays strictly west of the final replay window gives an explicit cut.
The displacement (-2,-2) retains both cosets on each supporting diagonal. -/

open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

/-- The whole walk visits a late site only once exactly when its full
drift class is a singleton in the first translating block. -/
theorem TurmiteInterop.Itinerary.Plan.unique_iff {w : Word} {s : State}
    (h : Plan w s) {K t : Nat} (c : h.Clear K) (ht : K ≤ t) :
    (∀ u, pos w s u = pos w s t → u = t) ↔
      h.keys.count (driftKey h.v (pos w s t)) = 1 := by
  let xs := (List.range (t+horizon h.p h.v+1)).filter fun u => pos w s u == pos w s t
  have mem (u : Nat) : u ∈ xs ↔ pos w s u = pos w s t := by
    simp only [xs,List.mem_filter,List.mem_range,beq_iff_eq]
    refine ⟨And.right,fun eq => ⟨?_,eq⟩⟩
    by_cases le : t ≤ u
    · exact Nat.lt_succ_of_le (return_lag h.tr h.positive h.moves
        (Nat.le_trans (Nat.le_of_lt c.1) ht) le eq)
    omega
  rw [← h.visit_count c ht,rank_filter]
  change _ ↔ xs.length = 1
  constructor
  · intro hits
    have nd : xs.Nodup := List.nodup_range.sublist (List.filter_sublist)
    have perm : xs.Perm [t] := by
      apply (List.perm_ext_iff_of_nodup nd (by simp)).mpr
      intro u
      rw [mem,List.mem_singleton]
      exact ⟨hits u,by rintro rfl; rfl⟩
    exact perm.length_eq
  · intro once u same
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp once
    have hu := (mem u).mpr same
    have h₀ := (mem t).mpr rfl
    rw [eq,List.mem_singleton] at hu h₀
    exact hu.trans h₀.symm

namespace AtlasFrontier.Mega100.Times
open TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open LastFailure
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] TurmiteLean.Highways.orbit

abbrev X := pos (ant band) blank
def base (i : Nat) := path[i]?.getD (0,0)
def keys := path.reverse.map (driftKey (-2,-2))
def degree (i : Nat) := keys.count (driftKey (-2,-2) (base i))

theorem table_counts : ((List.range 208).all fun i =>
    decide (0 < degree i ∧ degree i ≤ 16 ∧
      (degree i = 1 ↔ i = 2 ∨ i = 8 ∨ i = 30 ∨ i = 116))) = true := by decide +kernel

theorem edge : base 35 = (-299,-189) ∧
    ((List.range 208).all fun i =>
      decide ((base i).1 ≤ -299 ∧ (36 ≤ i → (base i).1 ≤ -300))) = true := by decide +kernel

variable (pre : Prior)
include pre

theorem block_eq : path = (List.range 208).map fun i => X (102375435+i) := by
  have walk := (Local.walk (entered pre) recorded).1
  apply List.ext_getElem
  · simp only [walk.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,walk.2]
  change _ = (TurmiteInterop.walk (PowerTransfer.word band.word)
    (PowerTransfer.state TurmiteLean.Highways.blank) (102375435+i)).cell
  rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]
  rfl

theorem at_base {i : Nat} (hi : i < 208) :
    base i = X (102375435+i) := by
  simp [base,block_eq pre,hi]

theorem translated_pos : Translates (ant band) blank 102375435 208 (-2,-2) :=
  (Mega56Handoff.row.from_blank (entered pre)).translates

omit pre in
theorem west_bound {x : Nat → Cell} {b : Nat → Cell}
    (tr : ∀ k i, i < 208 → x (102375435+i+208*k) = shift (scale (-2,-2) k) (b i))
    (edge : b 35 = (-299,-189) ∧
      ((List.range 208).all fun i =>
        decide ((b i).1 ≤ -299 ∧ (36 ≤ i → (b i).1 ≤ -300))) = true) :
    x 102377342 = (-317,-207) ∧ ∀ t, 102377343 ≤ t → (x t).1 < -317 := by
  constructor
  · have h := tr 9 35 (by decide)
    rw [edge.1] at h
    exact h
  intro t ht
  let i := (t-102375435)%208
  let k := (t-102375435)/208
  have hi : i < 208 := Nat.mod_lt _ (by decide)
  have eq : t = 102375435+i+208*k := by
    have := Nat.mod_add_div (t-102375435) 208
    unfold i k
    omega
  have bound := of_decide_eq_true (List.all_eq_true.mp edge.2 i (List.mem_range.mpr hi))
  have h := (congrArg x eq).trans (tr k i hi)
  rw [h]
  simp only [TurmiteInterop.shift,scale]
  omega

theorem copy (k i : Nat) (hi : i < 208) :
    X (102375435+i+208*k) = shift (scale (-2,-2) k) (base i) := by
  rw [at_base pre hi]
  exact iterate (translated_pos pre) k _ (by omega)

/-- The final visit to the window is at clock 102,377,342. -/
theorem escape :
    X 102377342 = (-317,-207) ∧ ∀ t, 102377343 ≤ t → (X t).1 < -317 :=
  west_bound (copy pre) edge

theorem clear {h : Plan (ant band) blank} (n : h.N = 102375435) (p : h.p = 208)
    {K : Nat} (hk : 102377343 ≤ K) : h.Clear K := by
  refine ⟨by omega,?_⟩
  intro t ht u hu same
  have bound := (atCut pre 220 (by decide)).from_blank.2 u (by omega)
  have early : -317 ≤ (X u).1 := bound.1
  change X u = X t at same
  rw [same] at early
  have late := (escape pre).2 t (by omega)
  omega

theorem visits :
    ∃ h : Plan (ant band) blank, h.N = 102375435 ∧ h.p = 208 ∧ h.v = (-2,-2) ∧
    ∀ K, 102377343 ≤ K → h.Clear K ∧ h.MinimumVisits K 1 := by
  obtain ⟨h,n,p,v,all⟩ := (Mega56Handoff.row.from_blank (entered pre)).visits
  refine ⟨h,n,p,v,fun K hk => ?_⟩
  have c := clear pre n p hk
  exact ⟨c,all K c⟩

theorem keys_eq {h : Plan (ant band) blank}
    (n : h.N = 102375435) (p : h.p = 208) (v : h.v = (-2,-2)) :
    h.keys = keys := by
  rw [Plan.keys,block,n,p,v]
  exact congrArg (fun xs : List Cell => xs.reverse.map (driftKey (-2,-2))) (block_eq pre).symm

theorem class_key {h : Plan (ant band) blank} {t : Nat} (ht : 102375435 ≤ t)
    (n : h.N = 102375435) (p : h.p = 208) (v : h.v = (-2,-2)) :
    driftKey h.v (pos (ant band) blank t) =
      driftKey (-2,-2) (base ((t-102375435)%208)) := by
  have i := Nat.mod_lt (t-102375435) (by decide : 0 < 208)
  have clock : h.N+h.phase t = 102375435 + (t-102375435)%208 := by
    rw [Plan.phase,n,p]
  have z := (congrArg X clock).trans (at_base pre i).symm
  exact (h.key_at (u := t) (by omega)).trans (congr (congrArg driftKey v) z)

omit pre in
theorem count_eq {xs ys : List Cell} {x y : Cell} (h : xs = ys) (g : x = y) :
    xs.count x = ys.count y := by rw [h,g]

theorem key_degree {h : Plan (ant band) blank} {t : Nat} (ht : 102375435 ≤ t)
    (n : h.N = 102375435) (p : h.p = 208) (v : h.v = (-2,-2)) :
    h.keys.count (driftKey h.v (pos (ant band) blank t)) = degree ((t-102375435)%208) :=
  count_eq (keys_eq pre n p v) (class_key pre ht n p v)

theorem late {t : Nat} (ht : 102377343 ≤ t) :
    let i := (t-102375435)%208
    rank X (X t) (t+horizon 208 (-2,-2)+1) = degree i ∧
    ((∀ u, X u = X t → u = t) ↔ (i = 2 ∨ i = 8 ∨ i = 30 ∨ i = 116)) := by
  obtain ⟨h,n,p,v,all⟩ := visits pre
  have c := (all _ ht).1
  have unique := h.unique_iff c (Nat.le_refl t)
  have count := h.visit_count c (Nat.le_refl t)
  have eq := key_degree pre (t := t) (by omega) n p v
  have i := Nat.mod_lt (t-102375435) (by decide : 0 < 208)
  rw [eq] at unique count
  rw [p,v] at count
  have data := of_decide_eq_true (List.all_eq_true.mp table_counts _ (List.mem_range.mpr i))
  exact ⟨count,unique.trans data.2.2⟩

end AtlasFrontier.Mega100.Times
