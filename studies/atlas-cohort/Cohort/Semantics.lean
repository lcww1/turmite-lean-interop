import Cohort.Rows

/-! Meaning of the computed columns. The least positive alternative and
the whole spectrum refer to the literal spelling, never to a trace key. -/
namespace AtlasCohort
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

def Row.accept (r : Row) (a : Nat) : Bool :=
  decide (0 < a) && (List.range r.m).all (fun j =>
    decide (letter r.ant ((a+j) % r.ant.turns.length) =
            letter r.ant (j % r.ant.turns.length)))

def Row.first (r : Row) : Option Nat :=
  (List.range r.ant.turns.length).find? r.accept

theorem Row.accept_iff (r : Row) (a : Nat) :
    r.accept a = true ↔ 0 < a ∧ Agrees r.ant r.m a := by
  simp [accept,List.all_eq_true,Agrees]

theorem Row.first_spec (r : Row) (ok : r.flex = true) :
    ∃ a, r.first = some a ∧ 0 < a ∧ a < r.ant.turns.length ∧ Agrees r.ant r.m a ∧
      ∀ b, 0 < b → b < a → ¬ Agrees r.ant r.m b := by
  obtain ⟨k,pos,lt,good⟩ := (rotationTest_iff _ _).mp ok
  cases h : r.first with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) k (List.mem_range.mpr lt)
      ((r.accept_iff _).mpr ⟨pos,good⟩))
  | some a =>
    have ha := (r.accept_iff _).mp (List.find?_some h)
    have size := List.mem_range.mp (List.mem_of_find?_eq_some h)
    refine ⟨a,rfl,ha.1,size,ha.2,?_⟩
    intro b hb early agree
    obtain ⟨_,as,bs,eq,reject⟩ := List.find?_eq_some_iff_append.mp h
    have mem := List.mem_range.mpr (Nat.lt_trans early size)
    have ordered := List.pairwise_lt_range (n := r.ant.turns.length)
    rw [eq] at mem ordered
    rcases List.mem_append.mp mem with before | after
    · have bad := reject b before
      rw [(r.accept_iff _).mpr ⟨hb,agree⟩] at bad
      contradiction
    · rcases List.mem_cons.mp after with e | later
      · omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 b later
        omega

/-- Mathematical statement counted for a flexible row. -/
def Row.Flexible (r : Row) : Prop :=
  let n := PowerTransfer.lastPhase r.literal
  (∀ d, 0 < d → ∃ t, Valid r.ant t ∧ Follows r.ant blank t ∧
    LeastLag (ObsPeriod (machine r.ant n) (encode t n)) (r.p*d)) ∧
  ∃ t, Valid r.ant t ∧ Follows r.ant blank t ∧
    ¬ Steady.Highway (machine r.ant n) (encode t n)

theorem Row.flex_iff (r : Row) (geo : r.Geometry) :
    r.flex = true ↔ r.Flexible := by
  obtain ⟨h,hp,_,visits⟩ := geo
  obtain ⟨K,c⟩ := h.clear_exists
  have rot := h.rotation_iff (fun _ _ _ => rfl) (visits K c)
  have len := PowerTransfer.alphabet r.literal
  constructor
  · intro ok
    have f := rot.mpr ok
    refine ⟨?_,h.aperiodic len c f⟩
    rw [← hp]
    exact h.all_multiples len c f
  · exact fun both => rot.mp ((h.flexible_iff len c).mpr both.2)

theorem Row.positional (r : Row) (geo : r.Geometry) :
    LeastLag (PosPeriod r.ant blank) r.p ∧
      (∃ N, Translates r.ant blank N r.p r.v) ∧ r.v ≠ (0,0) := by
  obtain ⟨h,hp,hv,_⟩ := geo
  rw [← hp, ← hv]
  exact ⟨⟨⟨h.positive,h.v,h.moves,h.N,h.tr⟩,h.minimal⟩,⟨h.N,h.tr⟩,h.moves⟩

/-- Precisely the union of all 86 prefix families and the 13 projections. -/
theorem mem_direct (r : Row) :
    r ∈ direct ↔ ∃ f ∈ families, ∃ s : List TurmiteLean.Rotor,
      s.length ≤ 16 - f.entry.opening.turns.length ∧ f.extend s = r := by
  simp only [direct,List.mem_flatMap,Family.rows,List.mem_map,mem_suffixes]

end AtlasCohort
