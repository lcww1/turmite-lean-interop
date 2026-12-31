import TurmiteInterop.TurnPrefix
import TurmiteInterop.CornerCertificate

/-! Disproof of a universal interpretation of the 21 local losses.
No data from the long replay are needed. -/
namespace AtlasFrontier.Sweep22.Opening
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false

def ref : Word := ⟨[.left,.left,.left,.right,.left,.left,.right],by decide⟩

theorem seven (u : Word) : SamePath ref u 26 ↔ TurnPrefix ref u 7 := by
  apply samePath_iff
  · exact ⟨(0,0),by decide +kernel⟩
  · have ok : ((List.range 26).all fun j =>
        decide (rank (pos ref blank) (pos ref blank j) j < 7)) = true := by decide +kernel
    intro t lt
    exact of_decide_eq_true (List.all_eq_true.mp ok t (List.mem_range.mpr lt))

variable {u : Word}

theorem initial (h : TurnPrefix ref u 7) : FirstChange u 3 := by
  have left (i : Nat) (lt : i < 3) : letter u (i % u.turns.length) = .left := by
    rw [← h i (by omega)]
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  have right : letter u (3 % u.turns.length) = .right := (h 3 (by decide)).symm.trans rfl
  have pos := List.length_pos_iff.mpr u.nonempty
  have len : 3 < u.turns.length := by
    apply Nat.lt_of_not_ge
    intro bad
    have := left (3 % u.turns.length) (Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) bad)
    rw [Nat.mod_mod,right] at this
    contradiction
  have start := left 0 (by decide)
  rw [Nat.zero_mod] at start
  rw [Nat.mod_eq_of_lt len] at right
  refine ⟨len,?_,by rw [start,right]; decide⟩
  intro i lt
  rw [start,← left i lt,Nat.mod_eq_of_lt (by omega : i < u.turns.length)]

private theorem record (i : Nat) (lt : i < 26) :
    (pos ref blank i = (0,1) ↔ i=15 ∨ i=19 ∨ i=23) ∧
    (Beyond false true (0,1) (pos ref blank i) → pos ref blank i = (0,1)) := by
  have ok : ((List.range 26).all fun j =>
      decide ((pos ref blank j = (0,1) ↔ j=15 ∨ j=19 ∨ j=23) ∧
        (Beyond false true (0,1) (pos ref blank j) → pos ref blank j = (0,1)))) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr lt))

/-- Any word with these seven initial periodic turns has the same
counterexample. At 24 there have already been three departures. -/
theorem remote_loss (h : TurnPrefix ref u 7) :
    FirstChange u 3 ∧
    (∀ t, Extreme false true (Reached u t) (0,1) ↔ 15 ≤ t ∧ t < 26) ∧
    rank (pos u blank) (0,1) 24 = 3 ∧
    pos u blank 24 = (0,0) ∧ pos u blank 25 = (-1,0) ∧ pos u blank 26 = (-1,1) := by
  have p := (seven u).mpr h
  have last : pos u blank 26 = (-1,1) := (p 26 (by decide)).symm.trans (by decide +kernel)
  refine ⟨initial h,?_,(p.rank_eq _ (by decide : 24 ≤ 26)).symm.trans (by decide +kernel),
    (p 24 (by decide)).symm.trans (by decide +kernel),
    (p 25 (by decide)).symm.trans (by decide +kernel),last⟩
  intro t
  constructor
  · rintro ⟨⟨i,le,atZ⟩,top⟩
    have lt : t < 26 := Nat.lt_of_not_ge fun late =>
      absurd (top (-1,1) ⟨26,late,last⟩ (by decide)) (by decide)
    have := (record i (by omega)).1.mp ((p i (by omega)).trans atZ)
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨15,lo,(p 15 (by decide)).symm.trans (by decide +kernel)⟩,?_⟩
    rintro _ ⟨i,le,rfl⟩
    rw [← p i (by omega)]
    exact (record i (by omega)).2

end AtlasFrontier.Sweep22.Opening
