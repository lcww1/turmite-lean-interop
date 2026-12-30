module

public import Corner.Gap

@[expose] public section


/-! Specialize the translation comparison to northeast unit drift. -/
namespace AtlasFrontier.Pair
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Comparison (mismatch)
set_option autoImplicit false

variable {w : Word} {p : Nat}

abbrev Positions (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift (1,1) 1 (orbit w t).cell

abbrev Poses (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).cell = shift (1,1) 1 (orbit w t).cell ∧
    (orbit w (t+p)).heading = (orbit w t).heading

abbrev Events (w : Word) (p T : Nat) : Prop :=
  ∀ t, T ≤ t → (orbit w (t+p)).observe = translate (1,1) 1 (orbit w t).observe

abbrev Gap (w : Word) (p A B : Nat) (bad : Nat → Option (Nat × Nat)) :=
  Translation.Gap w (1,1) p A B bad

namespace Gap
variable {A B : Nat} {bad : Nat → Option (Nat × Nat)}

theorem paired_reads (g : Gap w p A B bad) (t : Nat) (ht : A+1 ≤ t) :
    mismatch (orbit w t).read (orbit w (t+p)).read = bad t :=
  Translation.Gap.paired_reads g t ht

theorem poses_iff (g : Gap w p A B bad) (T : Nat) : Poses w p T ↔ A+1 ≤ T :=
  Translation.Gap.poses_iff g T

theorem positions_iff (g : Gap w p A B bad) (T : Nat) : Positions w p T ↔ A ≤ T :=
  Translation.Gap.positions_iff g T

theorem turns_iff (g : Gap w p A B bad) (T : Nat) :
    (∀ t, T ≤ t → relativeTurn w (t+p) = relativeTurn w t) ↔ A+1 ≤ T :=
  Translation.Gap.turns_iff g T

theorem events_iff (g : Gap w p A B bad) (T : Nat) : Events w p T ↔ B ≤ T :=
  Translation.Gap.events_iff g T

end Gap

/-- Recover the whole departure box from three checked panel visits. -/
theorem minimum_box {b : Zone} {T : Nat} {a z : Packed} {W : Panel} {x y h : Int}
    (entry : b.Entry a (orbit b.word T)) (ok : b.replay p a = some z)
    (r : Rectangle b.word T p b.drift W)
    (west : (x,h) ∈ departures b p a)
    (south : (x+1,y) ∈ departures b p a)
    (ne : (x+3,y+6) ∈ departures b p a) :
    (∀ c, Panel.Inside ⟨x,y,4,7⟩ c → W.Inside c) ∧ 28 ≤ W.width * W.height := by
  have inside : ∀ c ∈ departures b p a, W.Inside c := by
    rw [departures_eq entry ok]
    intro c mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    rw [run_orbit]
    exact r.inside j (List.mem_range.mp hj)
  have left := inside _ west
  have lo := inside _ south
  have hi := inside _ ne
  simp only [Panel.Inside] at left lo hi
  constructor
  · intro c hc
    simp only [Panel.Inside] at hc ⊢
    omega
  · exact Nat.mul_le_mul (show 4 ≤ W.width by omega) (show 7 ≤ W.height by omega)

/-- One extra row and one extra column contain the next copy. -/
theorem room (tight : Rectangle w 259 p (1,1) ⟨2,-1,4,7⟩) :
    ∀ i, i < p → Panel.Inside ⟨2,-1,5,8⟩ (shift (1,1) 1 (orbit w (259+i)).cell) := by
  intro i hi
  have inside := tight.inside i hi
  simp only [Panel.Inside,shift] at inside ⊢
  omega

end AtlasFrontier.Pair
