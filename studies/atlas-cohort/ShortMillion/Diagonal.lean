import ShortMillion.Bands
import ShortMillion.Profile

/-! A spatial description of the permitted initial phases on eighteen
complete diagonals. The statement is in physical coordinates, independent
of the choice of table order or of an enumeration of packets. -/
namespace AtlasFrontier.ShortMillion.Profile
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections
set_option autoImplicit false

private theorem located (x y : Int) (hx : 210 ≤ x) (hq : -33 ≤ x+y ∧ x+y ≤ -16) :
    ∃ r ∈ table, ∃ i, site plan 5 i r.1 = (x,y) ∧ phases r.2 = allowed x (x+y) := by
  obtain ⟨n,h,e⟩ := filled (x%42) (x+y) (by omega) hq
  refine ⟨_,h,(x/42-5).toNat,?_,?_⟩
  · simp only [site,plan,shift,scale,Prod.mk.injEq]
    omega
  · simp only [allowed,show x%42%2 = x%2 by omega] at e
    exact e

/-- Every cell on the eighteen diagonals is visited where x ≥ 210. -/
theorem coverage (x y : Int) (hx : 210 ≤ x) (hq : -33 ≤ x+y ∧ x+y ≤ -16) :
    ∃ t, X t = (x,y) := by
  obtain ⟨r,h,i,e,_⟩ := located x y hx hq
  have pos : 0 < r.2 := of_decide_eq_true (List.all_eq_true.mp shape.2.2 _ h)
  obtain ⟨t,hit,_⟩ := (visits h i 0).mpr pos
  exact ⟨t,hit.trans e⟩

/-- The local phase constraint on these eighteen diagonals depends only
on the diagonal and x parity. -/
theorem diagonal (x y : Int) (hx : 210 ≤ x) (hq : -33 ≤ x+y ∧ x+y ≤ -16) (a : Nat) :
    Fits w blank (x,y) a ↔ a ∈ allowed x (x+y) := by
  obtain ⟨r,h,i,e,ph⟩ := located x y hx hq
  rw [← e,← ph]
  exact permitted h i a

/-- On every board following this path, all initial colours in this
sixteen-diagonal region are zero, regardless of colours elsewhere. -/
theorem forced {b : State} (ok : Valid w b) (h : Follows w blank b)
    (x y : Int) (hx : 210 ≤ x) (hq : -33 ≤ x+y ∧ x+y ≤ -18) :
    b.symbols (x,y) = 0 := by
  have law := (follows_iff (s:=blank) ok (congrFun h.2 0) h.1).mp h (x,y)
  have mem := (diagonal x y hx (by omega) _).mp law
  simpa [allowed,show x+y ≠ -16 by omega,show x+y ≠ -17 by omega] using mem

/-- Restrict a proposed initial colouring to these eighteen diagonals. -/
def paint (f : Cell → Nat) : State :=
  {blank with symbols := fun z =>
    if 210 ≤ z.1 ∧ -33 ≤ z.1+z.2 ∧ z.1+z.2 ≤ -16 then f z else 0}

/-- Arbitrary simultaneous choices, including choices with infinite
support, work exactly when they meet the displayed local rule. -/
theorem paint_iff (f : Cell → Nat) :
    Valid w (paint f) ∧ Follows w blank (paint f) ↔
      ∀ x y : Int, 210 ≤ x → -33 ≤ x+y ∧ x+y ≤ -16 → f (x,y) ∈ allowed x (x+y) := by
  constructor
  · rintro ⟨ok,h⟩ x y hx hq
    have law := (follows_iff (s:=blank) ok (congrFun h.2 0) h.1).mp h (x,y)
    apply (diagonal x y hx hq _).mp
    simpa only [paint,ite_eq_left (And.intro hx hq)] using law
  intro choices
  have fit (z : Cell) : Fits w blank z ((paint f).symbols z) := by
    rcases z with ⟨x,y⟩
    simp only [paint]
    split
    · next h => exact (diagonal x y h.1 h.2 _).mpr (choices x y h.1 h.2)
    exact reference (valid_blank w) _
  have ok : Valid w (paint f) := fun z => (fit z).1
  exact ⟨ok,(follows_iff (s:=blank) ok rfl rfl).mpr fit⟩

end AtlasFrontier.ShortMillion.Profile
