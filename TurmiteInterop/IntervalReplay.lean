module

public import TurmiteInterop.MovingReplay
public import TurmiteInterop.TurnReplay

/-!
# Reusing local computations between sparse checkpoints

A list of parts describes one interval. Ordinary moves run the moving
tile interpreter. A hit names a previously proved local computation and
the translation to its new position. The checker computes intermediate
states internally. Only the final pose and complete trie are supplied
for comparison, together with the total number of physical moves.
-/
@[expose] public section
namespace TurmiteInterop.IntervalReplay
open SparseReplay
set_option autoImplicit false

/-- A source certificate fixes the word, duration, states and footprint.
A seed replays it at its original coordinates with exact starting phases.
Translated hits may require exact phases or just compatible turns. -/
inductive Part (w : Word) where
  | direct (n : Nat)
  | seed {s t : State} {n : Nat} {sites : List Cell}
      (proof : LocalReplay.Certificate w s t n sites)
  | turnSeed {s t : State} {n : Nat} {entries : List TurnReplay.Entry}
      (proof : TurnReplay.Certificate w s t n entries)
  | exactHit {s t : State} {n : Nat} {sites : List Cell} (v : Cell)
      (proof : LocalReplay.Certificate w s t n sites)
  | turnHit {s t : State} {n : Nat} {entries : List TurnReplay.Entry} (v : Cell)
      (proof : TurnReplay.Certificate w s t n entries)

variable {w : Word} {g : Replay.Frame} {a b : Snapshot} {n : Nat}
  {p : Part w} {parts : List (Part w)}

def Part.duration : Part w → Nat
  | .direct n => n
  | @Part.seed _ _ _ n _ _ | @Part.turnSeed _ _ _ n _ _ => n
  | @Part.exactHit _ _ _ n _ _ _ | @Part.turnHit _ _ _ n _ _ _ => n

def Part.seeded : Part w → Nat
  | .seed _ | .turnSeed _ => 1
  | _ => 0

def Part.hits : Part w → Nat
  | .exactHit _ _ | .turnHit _ _ => 1
  | _ => 0

def Part.reused : Part w → Nat
  | @Part.exactHit _ _ _ n _ _ _ | @Part.turnHit _ _ _ n _ _ _ => n
  | _ => 0

def duration (parts : List (Part w)) : Nat := (parts.map Part.duration).sum
def seeded (parts : List (Part w)) : Nat := (parts.map Part.seeded).sum
def hits (parts : List (Part w)) : Nat := (parts.map Part.hits).sum
def reused (parts : List (Part w)) : Nat := (parts.map Part.reused).sum

def exactStep (g : Replay.Frame) (a : Snapshot) (s t : State)
    (sites : List Cell) (v : Cell) (allowed : Bool) : Option Snapshot :=
  if allowed && (decide (a.cell = shift v s.cell ∧ a.heading = s.heading) &&
      sites.all (LocalReplay.fits g s t v a)) then
    some (LocalReplay.replace g t sites v a)
  else none

/-- A single computation returns the next complete state, without
requiring a proposed intermediate checkpoint. A counted hit must have
positive duration and nonzero displacement. -/
def apply (g : Replay.Frame) (w : Word) (a : Snapshot) : Part w → Option Snapshot
  | .direct k => MovingReplay.run g w k a
  | @Part.seed _ s t n sites _ => exactStep g a s t sites (0,0) (decide (0 < n))
  | @Part.turnSeed _ s t n entries _ =>
    exactStep g a s t (entries.map Prod.fst) (0,0) (decide (0 < n))
  | @Part.exactHit _ s t n sites v _ =>
    exactStep g a s t sites v (decide (0 < n ∧ v ≠ (0,0)))
  | @Part.turnHit _ s t n entries v _ =>
    if decide (0 < n ∧ v ≠ (0,0)) &&
        (decide (a.cell = shift v s.cell ∧ a.heading = s.heading) &&
          entries.all (TurnReplay.fits g w s v a)) then
      some (TurnReplay.replace g w t entries v a)
    else none

def run (g : Replay.Frame) (w : Word) (a : Snapshot) : List (Part w) → Option Snapshot
  | [] => some a
  | p :: ps => (apply g w a p).bind fun next => run g w next ps

def check (g : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) (b : Snapshot)
    (parts : List (Part w)) : Bool :=
  decide (duration parts = n) && decide (run g w a parts = some b)

theorem exactStep_iff {s t : State} {sites : List Cell} {v : Cell} {allowed : Bool} :
    exactStep g a s t sites v allowed = some b ↔
      allowed = true ∧ LocalReplay.check g s t sites v a b = true := by
  simp [exactStep, LocalReplay.check, and_assoc]

theorem turnHit_iff {s t : State} {entries : List TurnReplay.Entry} {v : Cell}
    {proof : TurnReplay.Certificate w s t n entries} :
    apply g w a (.turnHit v proof) = some b ↔
      (0 < n ∧ v ≠ (0,0)) ∧ TurnReplay.check g w s t entries v a b = true := by
  simp [apply, TurnReplay.check, and_assoc]

theorem apply_sound (ok : apply g w a p = some b) :
    Segment g w a b p.duration := by
  cases p with
  | direct k =>
    exact MovingReplay.certify (decide_eq_true ok)
  | seed proof =>
    exact LocalReplay.certify proof (exactStep_iff.mp ok).2
  | turnSeed proof =>
    exact LocalReplay.certify proof.base (exactStep_iff.mp ok).2
  | exactHit v proof =>
    exact LocalReplay.certify proof (exactStep_iff.mp ok).2
  | turnHit v proof =>
    exact TurnReplay.certify proof (turnHit_iff.mp ok).2

theorem run_sound (ok : run g w a parts = some b) :
    Segment g w a b (duration parts) := by
  induction parts generalizing a with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons p ps ih =>
    rw [run] at ok
    cases first : apply g w a p with
    | none => simp [first] at ok
    | some mid =>
      have last := ih (a := mid) (by simpa [first] using ok)
      exact (apply_sound first).append last

theorem certify (ok : check g w a n b parts = true) : Segment g w a b n := by
  obtain ⟨len,done⟩ := Bool.and_eq_true_iff.mp ok
  rw [← of_decide_eq_true len]
  exact run_sound (of_decide_eq_true done)

end TurmiteInterop.IntervalReplay
