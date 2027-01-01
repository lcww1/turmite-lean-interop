import Loss1662.Multiplicity

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Waiting Common)
open GapBlank.Covers

variable {T i S m n : Nat} {b : Strip} (c : Entry T)
include c

/-- Includes even those overlaps with an empty intersection. -/
theorem overlap_range (ov : Overlap S) : T+1270 ≤ S ∧ S < T+18688 := by
  have tmp := ov
  obtain ⟨a,_,p,_,_,bad,_⟩ := tmp
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ((interrupted_at c.toArrivalWithMarks _ _ p).mp bad).1
  obtain ⟨s,mem,h,_⟩ := locate ((overlap c).mp ov)
  have ok := (validated mem).1
  simp only [Span.stable,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold Span.Has at h
  omega

omit c in
private theorem touched (xs : List Nat) :
    touches (fun j => j=m ∨ j=n) xs ↔ min m 39 ∈ xs ∨ min n 39 ∈ xs := by
  constructor
  · rintro ⟨k,rfl|rfl,h⟩
    · exact .inl h
    exact .inr h
  rintro (h|h)
  · exact ⟨m,.inl rfl,h⟩
  exact ⟨n,.inr rfl,h⟩

/-- Orientation of a pair is immaterial. -/
theorem pair_labels (mem : b ∈ strips) (h : b.Has i) :
    Pair T i m n ↔ (min m 39 ∈ b.left ∧ min n 39 ∈ b.right) ∨
      (min n 39 ∈ b.left ∧ min m 39 ∈ b.right) := by
  have legal := legal mem
  simp only [Strip.legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at legal
  have exclude := legal.1.1.1.1.2
  have ex := legal.1.1.1.2
  have no (u) (g : min u 39 ∈ b.left ∨ min u 39 ∈ b.right) : ¬Removes T i u := by
    intro r
    have ha := ((single c mem h).mp r).2
    exact g.elim (fun e => (exclude _ e).2 ha) (fun e => ex _ e ha)
  have ready (u) (g : min u 39 ∈ b.left ∨ min u 39 ∈ b.right) : Waiting (T+i) u := by
    have e := legal.1.1.1.1.1.2 (min u 39)
      (g.elim (fun r => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr r))))
        (fun r => List.mem_append.mpr (.inr r)))
    exact (waits c mem h).mpr (by omega)
  have test (p : Waiting (T+i) m) (q : Waiting (T+i) n) :
      (¬∃ z, Common T i z ∧ Hit T i m z ∧ Hit T i n z) ↔
        b.trigger (fun j => j=m ∨ j=n) := by
    have only (u) (g : u=m ∨ u=n) : Waiting (T+i) u := by rcases g with rfl|rfl <;> assumption
    rw [← on_loss c only mem h]
    apply not_congr
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun g k d => by rcases d with rfl|rfl;exact g.1;exact g.2,
       fun g => ⟨g _ (.inl rfl),g _ (.inr rfl)⟩⟩
  constructor
  · rintro ⟨p,q,_,x,y,e⟩
    have f := (test p q).mp e
    simp only [Strip.trigger,touched] at f
    rcases f with (j|j)|⟨a|a,d|d⟩
    · exact (x ((single c mem h).mpr ⟨p.1,j⟩)).elim
    · exact (y ((single c mem h).mpr ⟨q.1,j⟩)).elim
    · exact ((exclude _ a).1 d).elim
    · exact .inl ⟨a,d⟩
    · exact .inr ⟨a,d⟩
    exact ((exclude _ a).1 d).elim
  intro e
  have u := e.imp And.left And.right
  have v := e.symm.imp And.left And.right
  have p := ready _ u
  have q := ready _ v
  refine ⟨p,q,?_,no _ u,no _ v,(test p q).mpr (.inr ?_)⟩
  · intro eq
    subst n
    exact e.elim (fun g => (exclude _ g.1).1 g.2) (fun g => (exclude _ g.1).1 g.2)
  exact ⟨(touched _).mpr (e.imp And.left And.left),(touched _).mpr (e.symm.imp And.right And.right)⟩

end AtlasFrontier.LastFailure.Loss1662
