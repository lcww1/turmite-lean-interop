import Mega100.Region

/-! The same physical site blocks every admissible lag before offset
244. Two columns and two rows of departures suffice to locate it. -/
namespace AtlasFrontier.Mega100.Times
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open TurmiteInterop.Itinerary (scale)
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] orbit

variable (pre : Prior)
include pre

/-- Four actual departures force the row and column of the last obstruction. -/
theorem forcing :
    (orbit band.word 102375562).cell = (-301,-189) ∧
    (orbit band.word 102375678).cell = (-301,-191) ∧
    (orbit band.word 102375642).cell = (-303,-185) ∧
    (orbit band.word 102375847).cell = (-304,-185) := by
  obtain ⟨_,_,_,_,_,x,y,z,t,_⟩ := markers
  exact ⟨(fields pre 138 (by decide)).1.trans x,(fields pre 254 (by decide)).1.trans y,
    (fields pre 218 (by decide)).1.trans z,(fields pre 423 (by decide)).1.trans t⟩

theorem required {S q : Nat} {U : Panel} (lo : 102375435 ≤ S) (hi : S < 102375679)
    (len : 208 ≤ q) (cover : ∀ i, i < q → U.Inside (orbit band.word (S+i)).cell) :
    U.Inside (-301,-185) := by
  obtain ⟨a,b,c,d⟩ := forcing pre
  have includes (t : Nat) (left : S ≤ t) (right : t < S+q) :
      U.Inside (orbit band.word t).cell := by
    simpa only [Nat.add_sub_of_le left] using cover (t-S) (by omega)
  have x : U.west ≤ -301 ∧ -301 < U.west+U.width := by
    by_cases early : S ≤ 102375562
    · have h := includes _ early (by omega)
      rw [a] at h
      exact ⟨h.1,h.2.1⟩
    have h := includes 102375678 (by omega) (by omega)
    rw [b] at h
    exact ⟨h.1,h.2.1⟩
  refine ⟨x.1,x.2,?_⟩
  by_cases early : S ≤ 102375642
  · have h := includes _ early (by omega)
    rw [c] at h
    exact h.2.2
  have h := includes 102375847 (by omega) (by omega)
  rw [d] at h
  exact h.2.2

/-- Copy zero suffices for all 244 failed starts at every positive multiplier. -/
theorem blocker {S m : Nat} (lo : 102375435 ≤ S) (hi : S < 102375679) (hm : 0 < m) :
    Clash band.word S (208*m) (scale (-2,-2) m) 0 (-301,-185) 10 9 := by
  obtain ⟨a,b⟩ := constant_pair pre S m lo hm
  obtain ⟨U,h⟩ := hull_exists band.word S (show 0 < 208*m by omega)
  refine ⟨⟨U,h,(-301,-185),required pre lo hi (by omega) h.cover,shift_zero _ _⟩,a,?_,by decide⟩
  rw [show shift (scale (-2,-2) m) 1 (-301,-185) = shift (-2,-2) m (-301,-185) by
    simp [shift,scale]]
  exact b

theorem rectangle_lags (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 102375679 ≤ S ∧ Allowed 208 (-2,-2) q v := by
  constructor
  · rintro ⟨U,r⟩
    obtain ⟨lo,m,hm,rfl,rfl⟩ := ((clocks pre).event_lags r.positive).mp r.readings
    refine ⟨Nat.le_of_not_lt (fun hi => ?_), m,hm,rfl,rfl⟩
    exact (Clash.free r.readings r.positive r.moves).mp ⟨U,r⟩ _ _ _ _ (blocker pre lo hi hm)
  · rintro ⟨lo,m,hm,rfl,rfl⟩
    obtain ⟨U,u⟩ := hull_exists band.word S (show 0 < 208*m by omega)
    exact ⟨U,(passes pre).region_hull (region pre) closed lo hm u⟩

theorem starts (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ 102375679 ≤ S := by
  constructor
  · rintro ⟨q,v,yes⟩
    exact ((rectangle_lags pre S q v).mp yes).1
  · intro lo
    exact ⟨_,_,(rectangle_lags pre S _ _).mpr ⟨lo,1,by decide,rfl,rfl⟩⟩

end AtlasFrontier.Mega100.Times
