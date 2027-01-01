import Loss1662.Geometry

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

variable {s : Span} {T i m : Nat} {z : Cell} (c : Entry T) (stable : s.stable) (atS : s.Has i)

open TwoWait (Common)

theorem live_iff (entry : ArrivalWithMarks T) :
    Common T i z ↔ ∀ m ∈ live i, Hit T i m z := by
  constructor
  · intro f m mem
    obtain ⟨a,b⟩ := (interrupt entry).mp mem
    exact f m a b
  · exact fun f m hm h => f m ((interrupt entry).mpr ⟨hm,h⟩)

private theorem fold {a y : Int} {ms : List Nat} (f : Nat → Int)
    (h : ∀ m ∈ ms, f m ≤ y) (a0 : a ≤ y) :
    ms.foldr (fun m => max (f m)) a ≤ y := by
  induction ms with
  | nil => exact a0
  | cons m ms ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    rw [List.foldr_cons]
    have := ih h.2
    omega

private theorem down {a y : Int} {ms : List Nat} (f : Nat → Int)
    (h : ∀ m ∈ ms, y ≤ f m) (a0 : y ≤ a) :
    y ≤ ms.foldr (fun m => min (f m)) a := by
  induction ms with
  | nil => exact a0
  | cons m ms ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    rw [List.foldr_cons]
    have := ih h.2
    omega

private theorem first (n : 2 ≤ s.ms.length) : s.ms.headD 1 ∈ s.ms := by
  cases e : s.ms with
  | nil => simp [e] at n
  | cons => simp [List.headD]

include c stable atS

theorem sweep (many : 2 ≤ s.ms.length) (common : Common T i z) :
    z ∈ s.scan ∧ axis.idle z ∧ axis.Q z ∧ s.L ≤ z.1 := by
  have good := (live_iff c.toArrivalWithMarks).mp common
  have all (m : Nat) (mem : m ∈ s.ms) := by
    rw [constant stable atS] at mem
    exact bounds c stable atS ((listed _ _).mp mem).1 (good m mem)
  have a := all _ (first many)
  have hm := first many
  rw [constant stable atS] at hm
  obtain ⟨off,q,_⟩ := (witness c stable atS ((listed _ _).mp hm).1).mp (good _ hm)
  refine ⟨?_,off,q,a.1⟩
  rw [Span.scan,List.mem_flatMap]
  refine ⟨(z.1-s.L).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show s.L+((z.1-s.L).toNat:Int) = z.1 by omega]
  have low := fold (ms:=s.ms) (s.floor z.1) (fun m h => (all m h).2.2.1) a.2.2.1
  have high := down (ms:=s.ms) (roof z.1) (fun m h => (all m h).2.2.2.1) a.2.2.2.2
  unfold Span.column
  dsimp only
  rw [List.mem_map]
  exact ⟨(z.2-s.ms.foldr (fun m => max (s.floor z.1 m)) (s.floor z.1 (s.ms.headD 1))).toNat,List.mem_range.mpr (by omega),Prod.ext rfl (by dsimp;omega)⟩

end AtlasFrontier.LastFailure.Loss1662
