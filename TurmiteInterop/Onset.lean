module

public import TurmiteInterop.LeastTranslation

/-! Entry geometry for arbitrary literal words and starts.
Merlin's BusyAnt argument, 2 January 2027. See docs/BusyAntGeometry.md. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Onset
open Itinerary

def Exact (tail : Nat → Prop) (N : Nat) : Prop :=
  tail N ∧ ∀ B, tail B → N ≤ B

def Poses (w : Word) (s : State) (N p : Nat) (v : Cell) : Prop :=
  ∀ t, N ≤ t → pos w s (t+p) = shift v (pos w s t) ∧ dir w s (t+p) = dir w s t

def Turns (w : Word) (s : State) (N p : Nat) : Prop :=
  ∀ t, N ≤ t → letter w (old w s (t+p)) = letter w (old w s t)

abbrev PositionStart (w : Word) (s : State) (p : Nat) (v : Cell) :=
  Exact (fun N => Translates w s N p v)
abbrev PoseStart (w : Word) (s : State) (p : Nat) (v : Cell) :=
  Exact (fun N => Poses w s N p v)
abbrev ObservationStart (w : Word) (s : State) (p : Nat) (v : Cell) :=
  Exact (fun N => Repeats w s N p v)

variable {w : Word} {s : State} {N M p q t : Nat} {v u : Cell}

theorem pose_of_position (tr : Translates w s N p v) : Poses w s (N+1) p v :=
  fun i hi => ⟨tr i (by omega), moved_heading tr hi⟩

theorem turns_of_pose (h : Poses w s N p v) : Turns w s N p := by
  intro i hi
  have e := (h (i+1) (by omega)).2
  rw [show i+1+p = i+p+1 by omega, next_dir, next_dir w s i, (h i hi).2] at e
  exact turn_inj e

/-- A pose at the next clock fixes the preceding cell, even at the entry. -/
theorem preceding (z : pos w s (t+1+p) = shift v (pos w s (t+1)))
    (h : dir w s (t+1+p) = dir w s (t+1)) :
    pos w s (t+p) = shift v (pos w s t) := by
  rw [show t+1+p = t+p+1 by omega] at z h
  rw [next_pos, next_pos w s t, h, ← shift_neighbour] at z
  cases e : dir w s (t+1) <;> rw [e] at z <;>
    simp only [neighbour, Prod.mk.injEq] at z <;> exact Prod.ext (by omega) (by omega)

theorem extend_position (h : Poses w s (N+1) p v) : Translates w s N p v := by
  intro i hi
  exact preceding (h (i+1) (by omega)).1 (h (i+1) (by omega)).2

theorem exact_pose (start : PositionStart w s p v N) (posN : 0 < N) :
    PoseStart w s p v (N+1) := by
  refine ⟨pose_of_position start.1, fun B h => ?_⟩
  have := start.2 (B-1) (extend_position (fun t ht => h t (by omega)))
  omega

/-- At zero the first incoming heading is free. Both outcomes are allowed. -/
theorem zero_pose (tr : Translates w s 0 p v) :
    Poses w s 0 p v ↔ dir w s p = s.heading := by
  constructor
  · intro h
    simpa [dir, walk] using (h 0 (by omega)).2
  · intro h i hi
    cases i with
    | zero => exact ⟨tr 0 hi, by simpa [dir,walk] using h⟩
    | succ i => exact pose_of_position tr _ (by omega)

def Separates (w : Word) : Prop :=
  ∀ a b, a < w.turns.length → b < w.turns.length → letter w a = letter w b → a = b

def binary : Word := ⟨[.right,.left], by decide⟩

theorem separates_binary : Separates binary := by
  intro a b ha hb
  change a < 2 at ha
  change b < 2 at hb
  have x : a = 0 ∨ a = 1 := by omega
  have y : b = 0 ∨ b = 1 := by omega
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> decide

theorem observation_iff_pose (ok : Valid w s) (sep : Separates w) :
    Repeats w s N p v ↔ Poses w s N p v := by
  refine ⟨fun h i hi => ⟨(h i hi).1,(h i hi).2.1⟩,fun h i hi => ?_⟩
  exact ⟨(h i hi).1,(h i hi).2,
    sep _ _ (read_valid ok _) (read_valid ok _) (turns_of_pose h i hi)⟩

theorem exact_binary (ok : Valid binary s) (start : PositionStart binary s p v N)
    (posN : 0 < N) : ObservationStart binary s p v (N+1) := by
  have h := exact_pose start posN
  exact ⟨(observation_iff_pose ok separates_binary).mpr h.1,
    fun B k => h.2 B ((observation_iff_pose ok separates_binary).mp k)⟩

/-- Componentwise version of the commuting-action argument in Corner/Onset.
Advance by p repeatedly to the second tail. A pure turn trace works too. -/
theorem pullback_field {α : Type} {f : Nat → α} (hp : 0 < p)
    (a : ∀ i, N ≤ i → f (i+p) = f i) (b : ∀ i, M ≤ i → f (i+q) = f i) :
    ∀ i, N ≤ i → f (i+q) = f i := by
  have lift (i : Nat) (hi : N ≤ i) (k : Nat) : f (i+p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, a _ (by omega), ih]
  intro i hi
  have := Nat.le_mul_of_pos_left M hp
  have e := b (i+p*M) (by omega)
  rwa [show i+p*M+q = i+q+p*M by omega, lift (i+q) (by omega), lift i hi] at e

theorem pullback_pose (hp : 0 < p) (a : Poses w s N p v) (b : Poses w s M q u) :
    Poses w s N q u := by
  have tr : Translates w s N p v := fun i h => (a i h).1
  have tr' : Translates w s M q u := fun i h => (b i h).1
  exact fun i hi => ⟨pullback_translation tr hp tr' i hi,
    pullback_field (f := dir w s) hp (fun j h => (a j h).2) (fun j h => (b j h).2) i hi⟩

theorem pullback_observation (hp : 0 < p) (a : Repeats w s N p v)
    (b : Repeats w s M q u) : Repeats w s N q u := by
  have pose := pullback_pose hp (v := v) (u := u) (q := q) (N := N) (M := M)
    (w := w) (s := s) (fun i h => ⟨(a i h).1,(a i h).2.1⟩)
    (fun i h => ⟨(b i h).1,(b i h).2.1⟩)
  exact fun i hi => ⟨(pose i hi).1,(pose i hi).2,
    pullback_field (f := old w s) hp (fun j h => (a j h).2.2) (fun j h => (b j h).2.2) i hi⟩

/-- Apply in both directions to any pair of valid lags for the same observable. -/
theorem same_start {A B : Nat → Prop} (start : Exact A N) (other : B M)
    (ab : ∀ i j, A i → B j → B i) (ba : ∀ i j, B i → A j → A i) :
    Exact B N :=
  ⟨ab N M start.1 other, fun i h => start.2 i (ba i N h start.1)⟩

theorem observation_any_lag (hp : 0 < p) (hq : 0 < q)
    (start : ObservationStart w s p v N) (other : Repeats w s M q u) :
    ObservationStart w s q u N :=
  same_start start other (fun _ _ => pullback_observation hp) (fun _ _ => pullback_observation hq)

theorem pose_any_lag (hp : 0 < p) (hq : 0 < q)
    (start : PoseStart w s p v N) (other : Poses w s M q u) :
    PoseStart w s q u N :=
  same_start start other (fun _ _ => pullback_pose hp) (fun _ _ => pullback_pose hq)

theorem position_any_lag (hp : 0 < p) (hq : 0 < q)
    (start : PositionStart w s p v N) (other : Translates w s M q u) :
    PositionStart w s q u N :=
  same_start start other (fun _ _ x => pullback_translation x hp)
    (fun _ _ x => pullback_translation x hq)

theorem turns_any_lag (hp : 0 < p) (hq : 0 < q)
    (start : Exact (fun B => Turns w s B p) N) (other : Turns w s M q) :
    Exact (fun B => Turns w s B q) N :=
  same_start start other (fun _ _ => pullback_field (f := fun i => letter w (old w s i)) hp)
    (fun _ _ => pullback_field (f := fun i => letter w (old w s i)) hq)

end TurmiteInterop.Onset
