import PilotSixteen.Capacity

/-! A proof for the two independently growing edges. The witnesses
and path bounds are provided by the blank replay. -/
namespace AtlasFrontier.PilotSixteen
open TurmiteInterop
open PilotEight (Fits WestExit)
set_option autoImplicit false
set_option maxHeartbeats 6000000

def tight : Replay.Frame := ⟨-174,-176,329,341,4⟩

def radius (t : Nat) := if t ≤ 12247105 then PilotEight.radius t else 6

/-- Exact requirements here use only the two first departures outside
the old frame and the fact that no other side needs enlargement. -/
structure Evidence (w : Word) : Prop where
  west : WestExit w 5 12247105 84
  below : ∀ i, i < 15566608 → (pos w blank i).2 < 160
  north : pos w blank 15566608 = (-22,160)
  bounded : ∀ i, i ≤ 16777216 → tight.Inside (pos w blank i)

variable {w : Word}

theorem Evidence.fits (e : Evidence w) (m : Margins) (t : Nat) (ht : t ≤ 16777216) :
    Holds w m t ↔ (12247105 < t → 1 ≤ m.west) ∧ (15566608 < t → 1 ≤ m.north) := by
  constructor
  · intro h
    constructor
    · intro later
      have left := (h 12247105 later).1
      rw [e.west.landing] at left
      simp only [Margins.frame,PilotEight.box] at left
      omega
    · intro later
      have top := (h 15566608 later).2.2.2
      rw [e.north] at top
      simp only [Margins.frame] at top
      omega
  · rintro ⟨west,north⟩ i hi
    have range := e.bounded i (by omega)
    have x : i < 12247105 → -160 ≤ (pos w blank i).1 := fun h => (e.west.earlier i h).1
    have y := e.below i
    simp only [tight,Replay.Frame.Inside,Margins.frame] at range ⊢
    omega

theorem Evidence.attain (e : Evidence w) (t : Nat) (ht : t ≤ 16777216) :
    Holds w (needed t) t ∧ Holds w (both t) t := by
  rw [e.fits _ t ht, e.fits _ t ht]
  unfold needed both
  split <;> simp <;> try omega
  split <;> simp <;> omega

theorem Evidence.unique (e : Evidence w) {m : Margins} {t : Nat} (ht : t ≤ 16777216)
    (ok : Holds w m t) :
    (needed t).slots ≤ m.slots ∧ ((needed t).slots = m.slots ↔ m = needed t) := by
  obtain ⟨wlim,nlim⟩ := (e.fits m t ht).mp ok
  suffices ∀ p : Margins, p.west ≤ m.west → p.east ≤ m.east → p.south ≤ m.south →
      p.north ≤ m.north → p.slots ≤ m.slots ∧ (p.slots = m.slots ↔ m = p) by
    apply this
    all_goals unfold needed; split <;> first | (simp <;> omega) | (split <;> simp <;> omega)
  intro p a b c d
  unfold Margins.slots
  have x : 20+p.west+p.east ≤ 20+m.west+m.east := by omega
  have y : 21+p.south+p.north ≤ 21+m.south+m.north := by omega
  refine ⟨Nat.mul_le_mul x y,?_,fun eq => by rw [eq]⟩
  intro same
  have cx : 20+p.west+p.east = 20+m.west+m.east := by
    apply Classical.byContradiction; intro h
    have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne x h)
      (show 0 < 21+p.south+p.north by omega)
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ y))) same
  have cy := Nat.eq_of_mul_eq_mul_left (show 0 < 20+p.west+p.east by omega)
    (show (20+p.west+p.east)*(21+p.south+p.north) =
        (20+p.west+p.east)*(21+m.south+m.north) by rw [same,cx])
  cases p; cases m; congr <;> simp_all <;> omega

theorem Evidence.optimal (e : Evidence w) (plan : Nat → Margins)
    (valid : ∀ t ∈ endpoints, Holds w (plan t) t) :
    222411 ≤ capacity plan := by
  have minimum : capacity needed = 222411 := totals.2.2.2.2.1
  rw [← minimum]
  exact monotone fun _ h => (e.unique (endpoints_bound h) (valid _ h)).1

theorem Evidence.symmetric (e : Evidence w) (plan : Nat → Nat)
    (valid : ∀ t ∈ endpoints, Holds w ⟨plan t,plan t,plan t,plan t⟩ t) :
    238862 ≤ capacity (fun t => ⟨plan t,plan t,plan t,plan t⟩) := by
  have minimum : capacity both = 238862 := totals.2.2.2.2.2.1
  rw [← minimum]
  apply monotone
  intro t ht
  have lower : 12247105 < t → 1 ≤ plan t := ((e.fits _ t (endpoints_bound ht)).mp (valid t ht)).1
  unfold both
  split <;> exact Nat.mul_le_mul (by simp; omega) (by simp; omega)

end AtlasFrontier.PilotSixteen
