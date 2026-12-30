import LastFailure.Gaps
import FinalR.Clock
import Cohort.Primitive

/-! One local conflict at the preceding departure certifies the exact
observation clock. The spectrum of the full blank walk can be recovered
without assuming a visit-count classification or an earlier position clock. -/
namespace AtlasFrontier.LastFailure

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

variable {w : Word} {b : Zone} {a : Packed} {T p q S : Nat}
    {d v : Cell} {xs D : List Cell} {B : Panel}

def previous (a : Packed) := neighbour a.cell a.face.opposite

private theorem previous_cell (hit : b.Entry a (orbit b.word (T+1))) :
    (orbit b.word T).cell = previous a := by
  have e : (orbit b.word (T+1)).cell = a.cell := by simpa [Zone.expand] using hit.cell
  have f : (orbit b.word (T+1)).heading = a.face := hit.heading
  rw [previous,← e,← f]
  have rev (c : Cell) (u : Side) : neighbour (neighbour c u) u.opposite = c := by
    cases u <;> simp [neighbour,Side.opposite]
  simp only [orbit,step,rev]

/-- The predecessor is read just before writing. If the preceding readings
had agreed, the two corresponding writes would also have agreed. -/
theorem sharp_clock (hit : b.Entry a (orbit b.word T))
    (inv : Inventory b.word T p b.drift B D)
    (inbox : B.Inside (previous a)) (bad : previous a ∈ D)
    (tr : Translation.Events b.word b.drift p T) (S : Nat) :
    Translation.Events b.word b.drift p S ↔ T ≤ S := by
  refine ⟨fun e => ?_,fun start t ht => tr t (Nat.le_trans start ht)⟩
  cases T with
  | zero => omega
  | succ i =>
    by_cases h : i+1 ≤ S
    · exact h
    have conflict := (inv _ ⟨_,0,inbox,by simp⟩).mp bad
    have a0 : (orbit b.word (i+p)).cell = shift b.drift 1 (orbit b.word i).cell :=
      congrArg Reading.cell (e i (by omega))
    have a1 : (orbit b.word (i+p)).read = (orbit b.word i).read :=
      congrArg Reading.symbol (e i (by omega))
    apply False.elim
    apply conflict
    rw [← previous_cell hit,show i+1+p=i+p+1 by omega]
    simp only [orbit,step,a0,a1,ite_true]

section
open TurmiteInterop.Itinerary

/-- Recover divisibility and signed displacement from just the chronological
departure block and its certified translation. -/
theorem divisibility (tr : Translation.Events b.word b.drift p T)
    (pos : 0 < p) (moves : b.drift ≠ (0,0))
    (walk : Path b.word T p xs) (minimal : checkLeast xs b.drift p = true)
    (hq : 0 < q) (path : Translation.Positions b.word v q S) : Allowed p b.drift q v := by
  have leg : b.Tail p (orbit b.word T) := by
    refine ⟨pos,moves,?_⟩
    intro k j _
    rw [run_orbit,run_orbit,Nat.add_comm (p*k),← Nat.add_assoc]
    exact repeat_observe tr _ (by omega) k
  have link (i : Nat) : runFrom b.word blank i = orbit b.word i := by
    have e := run_orbit b.word 0 i
    rw [Nat.zero_add] at e
    exact e
  rw [← link] at leg
  have base : TurmiteInterop.Translates (ant b) TurmiteInterop.blank T p b.drift :=
    AtlasFrontier.translation leg
  have cell (j : Nat) :
      TurmiteInterop.pos (ant b) TurmiteInterop.blank j = (orbit b.word j).cell :=
    (physical b.word blank j).trans (congrArg State.cell (link j))
  have eq : xs = (List.range p).map fun i => TurmiteInterop.pos (ant b) TurmiteInterop.blank (T+i) := by
    apply List.ext_getElem
    · simp [walk.1]
    intro i h _
    rw [List.getElem_map,List.getElem_range,walk.2,cell]
  have least := checkLeast_sound (TurmiteInterop.valid_blank _) pos moves base
    (by rw [← eq]; exact minimal)
  let plan : Plan (ant b) TurmiteInterop.blank :=
    ⟨T,p,b.drift,TurmiteInterop.valid_blank _,pos,moves,base,least.2⟩
  apply plan.multiples hq (B := S)
  intro t ht
  simpa only [cell,TurmiteInterop.shift,shift,Int.natCast_one,Int.one_mul] using path t ht

end

/-- The full translation cut is exact. Any positive position lag on
any tail is a multiple, even if the position cut occurs earlier. -/
structure Spectrum (w : Word) (T p : Nat) (d : Cell) : Prop where
  positive : 0 < p
  moves : d ≠ (0,0)
  exactStart : ∀ S, Translation.Events w d p S ↔ T ≤ S
  only : ∀ {q v S}, 0 < q → Translation.Positions w v q S → Allowed p d q v

theorem spectrum_of_entry (hit : b.Entry a (orbit b.word T))
    (inv : Inventory b.word T p b.drift B D)
    (inbox : B.Inside (previous a)) (bad : previous a ∈ D)
    (tr : Translation.Events b.word b.drift p T)
    (pos : 0 < p) (moves : b.drift ≠ (0,0))
    (walk : Path b.word T p xs)
    (minimal : TurmiteInterop.Itinerary.checkLeast xs b.drift p = true) :
    Spectrum b.word T p b.drift :=
  ⟨pos,moves,sharp_clock hit inv inbox bad tr,
    fun hq positions => divisibility tr pos moves walk minimal hq positions⟩

namespace Spectrum
variable (c : Spectrum w T p d)
include c

theorem lags (hq : 0 < q) :
    Translation.Events w v q S ↔ T ≤ S ∧ Allowed p d q v := by
  constructor
  · intro e
    exact ⟨(any_event_iff c.positive c.exactStart S).mp ⟨q,v,hq,e⟩,
      c.only hq (S := S) (fun t ht => congrArg Reading.cell (e t ht))⟩
  · rintro ⟨lo,m,_,rfl,rfl⟩ t ht
    exact (repeat_observe ((c.exactStart S).mpr lo) t ht m).trans
      (by simp [translate,shift,TurmiteInterop.Itinerary.scale])

theorem least : Translation.Events w d p T ∧
    ∀ {q v S}, 0 < q → Translation.Positions w v q S → p ≤ q := by
  refine ⟨(c.exactStart T).mpr (Nat.le_refl _),?_⟩
  intro q v S hq path
  obtain ⟨m,hm,rfl,_⟩ := c.only hq path
  exact Nat.le_mul_of_pos_right _ hm

/-- Choosing a different positive lag, drift or rectangle cannot fill
any of the gaps at the least lag. Earlier starts fail as well. -/
theorem any (S : Nat) :
    (∃ q v, Good w S q v) ↔ T ≤ S ∧ Good w S p d := by
  constructor
  · rintro ⟨q,v,W,r⟩
    obtain ⟨lo,m,hm,rfl,rfl⟩ := (c.lags r.positive).mp r.readings
    obtain ⟨U,u⟩ := hull_exists w S c.positive
    exact ⟨lo,_,r.reduce_lag ((c.exactStart S).mpr lo) c.positive c.moves hm u⟩
  · exact fun h => ⟨_,_,h.2⟩

theorem gaps {rows : List Row} (h : Correct w T p d rows) (S : Nat) :
    Gap (fun t => ∃ q v, Good w t q v) T S ↔
      S ∈ Gaps.starts (threshold rows) T p := by
  have all (t : Nat) : (∃ q v, Good w t q v) ↔ Good w t p d := by
    rw [c.any]
    exact ⟨And.right,fun g => ⟨(c.exactStart _).mp g.choose_spec.readings,g⟩⟩
  rw [Gaps.spec c.positive h.heights]
  simp only [Gap,all]

theorem last {rows : List Row} {n : Nat} (h : Correct w T p d rows)
    (ok : lastFailed T p rows = some (T+n)) :
    (¬ ∃ q v, Good w (T+n) q v) ∧ ∀ S, T+n < S → ∃ q v, Good w S q v := by
  obtain ⟨no,yes⟩ := (h.last n).mp ok
  refine ⟨fun f => no ((c.any _).mp f).2,?_⟩
  intro S lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ S by omega)
  exact ⟨_,_,yes i (by omega)⟩

end Spectrum
end AtlasFrontier.LastFailure
