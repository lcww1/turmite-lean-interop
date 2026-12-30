import GapReturn.FourGeometry

/-! Exact local tests for the three late interruptions in Four.
Only the entrance, two neighbouring successes per interval and the
colours of at most three rays occur. No quadrant inventory is used. -/
namespace AtlasFrontier.LastFailure.Four
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open GapReturn (block)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- An interval of failed starts. Successful endpoints are separate hypotheses. -/
def Failed (T m a b : Nat) : Prop := ∀ i, a ≤ i → i < b → ¬ Works T m i

private def holds (m i : Nat) (z : Cell) := plan.any fun g =>
  decide (g.lo ≤ i%310 ∧ i%310 < g.stop ∧ (block g.box 3 3 (i/310) m).Inside z)

private def throughout (m a b : Nat) (z : Cell) :=
  (List.range (b-a)).all fun j => holds m (a+j) z

variable {T m a b : Nat} {z : Cell} (hit : Arrival T)
include hit

private theorem excludes (hm : 0 < m) (off : -364 < z.1+z.2)
    (ok : throughout m a b z = true) (bad : ¬ EmptyRay T m z) : Failed T m a b := by
  intro i lo hi pass
  have has := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at has
  obtain ⟨g,mem,test⟩ := List.any_eq_true.mp has
  obtain ⟨l,h,inside⟩ := of_decide_eq_true test
  have check : boxCheck m i (block g.box 3 3 (i/310) m) = true := by
    exact List.any_eq_true.mpr ⟨g,mem,decide_eq_true ⟨l,h,rfl,rfl,rfl,rfl⟩⟩
  exact bad (necessary hit hm (boxes hit hm check) off inside pass)

omit hit in
private theorem occupied {m : Nat} {z : Cell} (marked : ¬ BlankAt T z) : ¬ EmptyRay T m z :=
  fun clear => marked (by simpa [BlankAt] using clear 0)

/-- Just one nonzero cell suffices in each case. No successful starts
or absence hypotheses are required to force these failures. -/
theorem obstruction40 (mark : ¬ BlankAt T (81,-323)) : Failed T 40 4494 4648 :=
  excludes hit (by decide) (by decide) (by decide +kernel) (occupied mark)

theorem obstruction41first (mark : ¬ BlankAt T (87,-327)) : Failed T 41 4804 4960 :=
  excludes hit (by decide) (by decide) (by decide +kernel) (occupied mark)

theorem obstruction41second (mark : ¬ BlankAt T (91,-329)) : Failed T 41 5232 5268 :=
  excludes hit (by decide) (by decide) (by decide +kernel) (occupied mark)

/-- At 4494 the neighbouring boxes miss one cell, (81,−323). Its presence
anywhere on the ray also obstructs every later start up to 4648. -/
theorem gap40 (left : Works T 40 4493) (right : Works T 40 4648) :
    Failed T 40 4494 4648 ↔ ¬ EmptyRay T 40 (81,-323) := by
  refine ⟨?_,excludes hit (by decide) (by decide) (by decide +kernel)⟩
  intro fail free
  apply fail 4494 (by decide) (by decide)
  apply (comparison hit (U := ⟨-45,-453,126,131⟩) (B := ⟨-45,-453,127,131⟩)
    (W := ⟨-44,-455,127,132⟩) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) left right (fun z => z = (81,-323)) _ _).mpr
  · rintro _ rfl; exact free
  · rintro _ rfl; decide
  · intro z hz; simp only [Panel.Inside,Prod.ext_iff] at *; omega

/-- Different endpoints of the first 41 interval give different two-cell
differences. A common obstruction is sufficient, but a pair can do the same. -/
theorem gap41first (left : Works T 41 4803) (right : Works T 41 4960) :
    Failed T 41 4804 4960 ↔ ¬ EmptyRay T 41 (87,-327) ∨
      (¬ EmptyRay T 41 (87,-326) ∧ ¬ EmptyRay T 41 (88,-327)) := by
  constructor
  · intro fail
    by_cases common : EmptyRay T 41 (87,-327)
    · right
      constructor
      · intro free
        apply fail 4804 (by decide) (by decide)
        apply (comparison hit (U := ⟨-42,-459,129,134⟩) (B := ⟨-42,-459,130,134⟩)
          (W := ⟨-41,-461,130,134⟩) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) left right (fun z => z = (87,-326) ∨ z = (87,-327)) _ _).mpr
        · rintro _ (rfl|rfl)
          · exact free
          · exact common
        · rintro _ (rfl|rfl) <;> decide
        · intro z hz; simp only [Panel.Inside,Prod.ext_iff] at *; omega
      · intro free
        apply fail 4958 (by decide) (by decide)
        apply (comparison hit (U := ⟨-42,-459,129,134⟩) (B := ⟨-41,-461,130,135⟩)
          (W := ⟨-41,-461,130,134⟩) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) left right (fun z => z = (88,-327) ∨ z = (87,-327)) _ _).mpr
        · rintro _ (rfl|rfl)
          · exact free
          · exact common
        · rintro _ (rfl|rfl) <;> decide
        · intro z hz; simp only [Panel.Inside,Prod.ext_iff] at *; omega
    · exact Or.inl common
  rintro (main|⟨first,last⟩)
  · exact excludes hit (by decide) (by decide) (by decide +kernel) main
  intro i lo hi
  by_cases early : i < 4958
  · exact excludes hit (a := 4804) (b := 4958) (by decide) (by decide)
      (by decide +kernel) first i lo early
  · exact excludes hit (a := 4958) (b := 4960) (by decide) (by decide)
      (by decide +kernel) last i (by omega) hi

theorem gap41second (left : Works T 41 5231) (right : Works T 41 5268) :
    Failed T 41 5232 5268 ↔ ¬ EmptyRay T 41 (91,-329) := by
  refine ⟨?_,excludes hit (by decide) (by decide) (by decide +kernel)⟩
  intro fail free
  apply fail 5232 (by decide) (by decide)
  apply (comparison hit (U := ⟨-38,-464,129,136⟩) (B := ⟨-38,-464,130,136⟩)
    (W := ⟨-38,-464,130,135⟩) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) left right (fun z => z = (91,-329)) _ _).mpr
  · rintro _ rfl; exact free
  · rintro _ rfl; decide
  · intro z hz; simp only [Panel.Inside,Prod.ext_iff] at *; omega

end AtlasFrontier.LastFailure.Four
