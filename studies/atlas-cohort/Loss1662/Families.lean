import Loss1662.Check

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Common Waiting Survives)
open GapBlank.Covers

def Erased (T i : Nat) (chosen : Nat → Prop) :=
  2 ≤ (live i).length ∧ (∃ z, Common T i z) ∧ ¬∃ z, Survives T i chosen z

abbrev touches (chosen : Nat → Prop) (xs : List Nat) := Meets (fun m => min m 39) chosen xs

def Strip.trigger (b : Strip) (chosen : Nat → Prop) :=
  touches chosen b.erasers ∨ touches chosen b.left ∧ touches chosen b.right

variable {m i T : Nat} {b : Strip} {chosen : Nat → Prop}

theorem fold_key {xs : List Nat} (ok : regular xs) :
    min m 67 ∈ xs ↔ min m 39 ∈ xs := by
  by_cases le : m ≤ 39
  · rw [Nat.min_eq_left le,Nat.min_eq_left (show m ≤ 67 by omega)]
  rw [Nat.min_eq_right (show 39 ≤ m by omega)]
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))

theorem meets_iff {xs : List Nat} (ok : regular xs) :
    Meets (fun m => min m 67) chosen xs ↔ touches chosen xs :=
  exists_congr fun _ => and_congr_right fun _ => fold_key ok

variable (c : Entry T)
include c

theorem waits (mem : b ∈ strips) (h : b.Has i) : Waiting (T+i) m ↔ 15 ≤ m := by
  have ok := legal mem
  simp only [Strip.legal,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := ok.1.1.1.1.1.1
  unfold Strip.Has at h
  rw [waiting c.toArrivalWithMarks]
  unfold initialWait firstPass key
  repeat' first | omega | split

theorem single (mem : b ∈ strips) (h : b.Has i) :
    Removes T i m ↔ 0 < m ∧ min m 39 ∈ b.erasers := by
  have ok := legal mem
  simp only [Strip.legal,Bool.and_eq_true] at ok
  rw [erasers c mem h,fold_key ok.1.1.2]

theorem on_loss (only : ∀ m, chosen m → Waiting (T+i) m)
    (mem : b ∈ strips) (h : b.Has i) :
    (¬∃ z, Survives T i chosen z) ↔ b.trigger chosen := by
  obtain ⟨s,ms,atS,l,_⟩ := on_strip mem h
  have n := (of_decide_eq_true l).1
  obtain ⟨a,g⟩ := validated ms
  have valid := List.all_eq_true.mp (List.all_eq_true.mp pairs _ ms) _ mem
  have k : b.good s := by
    rw [Bool.or_eq_true,decide_eq_true_eq] at valid
    unfold Strip.Has at h
    unfold Span.Has at atS
    exact valid.resolve_left (by omega)
  have finite (m) (u : chosen m) : min m 67 ∈ s.waits :=
    ((times a atS c.toArrivalWithMarks).mp (only m u)).2
  have ok := legal mem
  simp only [Strip.legal,Bool.and_eq_true] at ok
  simp only [family c a atS (facts g n) n only]
  rw [exact_cover (key:=fun m => min m 67) finite k,meets_iff ok.1.1.2,
    meets_iff ok.1.2,meets_iff ok.2]
  rfl

/-- Complete classification over all offsets, arbitrary waiting subfamilies,
and all positive multipliers. Each successful cover contains one of the
listed singles or a pair, one from each indicated side. -/
theorem classify (only : ∀ m, chosen m → Waiting (T+i) m) :
    Erased T i chosen ↔ ∃ b ∈ strips, b.Has i ∧ b.trigger chosen := by
  constructor
  · rintro ⟨n,s,no⟩
    have loss : Loss T i := by
      refine ⟨n,s,?_⟩
      rintro ⟨z,e⟩
      exact no ⟨z,fun m hm g => e m hm g.2.1,
        fun m u => e m (only m u).1 ((only m u).2 _ (Nat.le_refl _))⟩
    obtain ⟨b,mem,h⟩ := (exactly c).mp loss
    exact ⟨b,mem,h,(on_loss c only mem h).mp no⟩
  rintro ⟨b,mem,h,fire⟩
  obtain ⟨n,s,_⟩ := (exactly c).mpr ⟨b,mem,h⟩
  exact ⟨n,s,(on_loss c only mem h).mpr fire⟩

end AtlasFrontier.LastFailure.Loss1662
