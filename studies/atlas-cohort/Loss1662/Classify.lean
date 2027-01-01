import Loss1662.Sweep

namespace AtlasFrontier.LastFailure.Loss1662
open TwoWait (axis band plan marks ArrivalWithMarks solver phase X Y quad idle)
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

open TwoWait (Common Waiting)
def Explains (T i : Nat) := GapBlank.Explains band.word (T+i) 260 axis.d
def Loss (T i : Nat) :=
  2 ≤ (live i).length ∧ (∃ z, Common T i z) ∧ ¬∃ z, Explains T i z
def Removes (T i m : Nat) :=
  Waiting (T+i) m ∧ (∃ z, Common T i z) ∧ ¬∃ z, Common T i z ∧ Hit T i m z

structure Facts (s : Span) : Prop where
  read : ∀ z ∈ s.scan, known z ∧ ∀ m ∈ s.ms, known (move m z)
  all : s.shared = s.scan.filter (fun z => s.ms.all (s.test z))
  ready : ∀ z ∈ s.shared, -s.H-132 ≤ z.2 ∧ ∀ m ∈ s.waits, known (move m z)
  keeps : s.kept = s.shared.filter (fun z => s.waits.all (s.test z))
  cuts : s.cuts = if s.shared.isEmpty then [] else
    s.waits.filter fun m => s.shared.all fun z => !s.test z m

theorem facts {s : Span} (ok : s.valid) (n : 2 ≤ s.ms.length) : Facts s := by
  rw [Span.valid,ite_eq_right (by omega)] at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

variable {s : Span} {T i m : Nat} {z : Cell} (c : Entry T) (stable : s.stable) (atS : s.Has i)
variable (f : Facts s) (n : 2 ≤ s.ms.length)
include c stable atS f n

theorem common : TwoWait.Common T i z ↔ z ∈ s.shared := by
  rw [f.all,List.mem_filter,List.all_eq_true]
  have mem (m : Nat) (h : m ∈ s.ms) := (constant stable atS) ▸ h
  constructor
  · intro h
    have a := (sweep c stable atS n h).1
    exact ⟨a,fun m hm => (test c stable atS ((listed _ _).mp (mem m hm)).1
      (f.read _ a).1 ((f.read _ a).2 m hm)).mpr
      ((live_iff c.toArrivalWithMarks).mp h _ (mem m hm))⟩
  rintro ⟨a,b⟩
  rw [live_iff c.toArrivalWithMarks,← constant stable atS]
  exact fun m hm => (test c stable atS ((listed _ _).mp (mem m hm)).1
    (f.read _ a).1 ((f.read _ a).2 m hm)).mp (b m hm)

theorem eventual (a : z ∈ s.shared) (hm : 67 ≤ m) :
    Hit T i m z ↔ phase T z ≠ 0 := by
  obtain ⟨_,off,q,l⟩ := sweep c stable atS n ((common c stable atS f n).mpr a)
  exact tail c stable atS hm (f.ready _ a).1 off q l

theorem waitTest (a : z ∈ s.shared) (wait : Waiting (T+i) m) :
    s.test z (min m 67) ↔ Hit T i m z := by
  obtain ⟨pos,g⟩ := (times stable atS c.toArrivalWithMarks).mp wait
  have b := (sweep c stable atS n ((common c stable atS f n).mpr a)).1
  rw [test c stable atS (by omega : 0 < min m 67) (f.read _ b).1 ((f.ready _ a).2 _ g)]
  by_cases h : m ≤ 67
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega),eventual c stable atS f n a (by decide),
    eventual c stable atS f n a (by omega)]

theorem explains : Explains T i z ↔ z ∈ s.kept := by
  rw [f.keeps,List.mem_filter,List.all_eq_true]
  constructor
  · intro h
    have a := (common c stable atS f n).mp (fun m pos g => h m pos g.2.1)
    refine ⟨a,fun m hm => ?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hm).1
    have w := (times stable atS c.toArrivalWithMarks (m:=1+1*j)).mpr
      ⟨by omega,by rwa [Nat.min_eq_left (by omega)]⟩
    have r := (waitTest c stable atS f n a w).mpr (h _ w.1 (w.2 _ (Nat.le_refl _)))
    rwa [Nat.min_eq_left (by omega)] at r
  rintro ⟨a,b⟩ m pos bad
  by_cases h : i < initialWait m
  · have w := (waiting c.toArrivalWithMarks).mpr ⟨pos,h⟩
    exact (waitTest c stable atS f n a w).mp
      (b _ ((times stable atS c.toArrivalWithMarks).mp w).2)
  have hit : m ∈ live i := (listed _ _).mpr ⟨pos,by
    cases e : TurmiteInterop.Interruptions.contains (pauses m) i with
    | true => rfl
    | false => exact (bad ((multiples c.toArrivalWithMarks i m pos).mpr ⟨by omega,e⟩)).elim⟩
  exact (live_iff c.toArrivalWithMarks).mp ((common c stable atS f n).mpr a) m hit

end AtlasFrontier.LastFailure.Loss1662
