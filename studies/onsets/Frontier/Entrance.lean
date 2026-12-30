module

public import Frontier.Atlas.Propagation

@[expose] public section


/-! Reduce the infinite ray agreement at the entrance to a finite list of
cell comparisons, assuming a bound on the earlier blank departures.
The bound and the readings still have to be established for the actual orbit. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

/-- A rectangle containing the earlier writes and a cutoff in copies of the drift. -/
structure Window where
  box : Panel
  copies : Nat

namespace Window
variable (r : Window) (b : Zone)

def region := { b with frame := r.box }

def gone (c : Cell) := b.Past c ∧ (r.region b).Past c
instance (c : Cell) : Decidable (r.gone b c) := by unfold gone; infer_instance

def finished : Bool := b.frame.cells.all fun c =>
  decide (b.flag c → r.gone b (shift b.drift r.copies c))

def targets : List Cell :=
  (b.frame.cells.filter fun c => decide (b.flag c)).flatMap fun c =>
    ((List.range r.copies).map fun k => shift b.drift k c).filter fun z => !decide (r.gone b z)

def bounded (T : Nat) : Prop :=
  ∀ i, i < T → r.box.Inside (orbit b.word i).cell

def compare (a : Packed) (T : Nat) : Prop :=
  let actual := orbit b.word T
  actual.cell = a.cell ∧ actual.heading = a.face ∧
    ∀ z ∈ r.targets b, actual.symbols z = (b.expand a).symbols z

variable {r b} {a : Packed} {T : Nat} {z : Cell}

theorem outside (bounds : r.bounded b T) (off : ¬ r.box.Inside z) :
    (orbit b.word T).symbols z = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have ne : z ≠ (orbit b.word T).cell := fun e => off (e.symm ▸ bounds T (by omega))
    simp only [orbit,step,ite_eq_right ne]
    exact ih (fun i hi => bounds i (by omega))

theorem target_scope (mem : z ∈ r.targets b) : b.Scope z := by
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,_,eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact ⟨c,k,of_decide_eq_true (List.mem_filter.mp hc).2,eq.symm⟩

theorem cover (ok : r.finished b = true) (onRay : b.Scope z) :
    z ∈ r.targets b ∨ r.gone b z := by
  obtain ⟨c,k,active,rfl⟩ := onRay
  have mem := b.frame.covers active.1
  by_cases lt : k < r.copies
  · by_cases done : r.gone b (shift b.drift k c)
    · exact Or.inr done
    left
    apply List.mem_flatMap.mpr
    exact ⟨c,List.mem_filter.mpr ⟨mem,decide_eq_true active⟩,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩,by simp [done]⟩⟩
  · right
    have base := (of_decide_eq_true (List.all_eq_true.mp ok c mem)) active
    have le : r.copies ≤ k := by omega
    clear lt
    induction le with
    | refl => exact base
    | step _ ih =>
      rw [← next_shift]
      exact ⟨b.beyond ih.1,(r.region b).beyond ih.2⟩

/-- Under the finite write bound, the finite comparison is equivalent to
the original infinite-scope condition on the blank walk. -/
theorem entry_iff (ok : r.finished b = true) (bounds : r.bounded b T) :
    b.Entry a (orbit b.word T) ↔ r.compare b a T := by
  constructor
  · intro hit
    refine ⟨by simpa [Zone.expand] using hit.cell,hit.heading,fun c mem => ?_⟩
    simpa using hit.field c (target_scope mem)
  · rintro ⟨cell,heading,agree⟩
    refine ⟨by simpa [Zone.expand] using cell,heading,fun c scope => ?_⟩
    rw [shift_zero]
    rcases cover ok scope with mem | gone
    · exact agree c mem
    · have off : ¬ r.box.Inside c := by
        have past := gone.2
        unfold Zone.Past region at past
        simp only at past
        unfold Panel.Inside
        omega
      rw [outside bounds off]
      simp [Zone.expand,b.absent a gone.1]

end Window
end AtlasFrontier
