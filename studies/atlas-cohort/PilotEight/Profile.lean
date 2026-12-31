import PilotEight.Frames

/-! Measure frame capacity by tile slots at the ends of the physical
blocks. This concerns all earlier departures. The current head may be
outside until its next move requires a write. -/
namespace AtlasFrontier.PilotEight
open TurmiteInterop
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The pilot frame widened symmetrically by k whole tiles per edge. -/
def box (k : Nat) : Replay.Frame :=
  ⟨-80 - 16 * (k : Int), -96 - 16 * (k : Int), 160+32*k, 176+32*k, 4⟩

def Fits (w : Word) (k n : Nat) : Prop :=
  ∀ i, i < n → (box k).Inside (pos w blank i)

structure WestExit (w : Word) (k t : Nat) (y : Int) : Prop where
  earlier : Fits w k t
  landing : pos w blank t = ((box k).west - 1,y)
  heading : dir w blank t = .west

variable {w : Word} {k t : Nat} {y : Int}

/-- The prefix ending at the landing still fits. Every longer one fails. -/
theorem WestExit.horizon (e : WestExit w k t y) (n : Nat) : Fits w k n ↔ n ≤ t := by
  constructor
  · intro f
    by_cases h : t < n
    · have lower := (f t h).1
      rw [e.landing] at lower
      simp at lower
      omega
    · omega
  · intro h i hi
    exact e.earlier i (by omega)

theorem WestExit.first_x (e : WestExit w k t y) (i : Nat) (before : i < t) :
    (pos w blank t).1 < (pos w blank i).1 := by
  rw [e.landing]
  have lower := (e.earlier i before).1
  simp only
  omega

theorem Fits.weaken {n l m : Nat} (h : Fits w k n) (wide : k ≤ l) (short : m ≤ n) :
    Fits w l m := by
  intro i hi
  have inside := h i (by omega)
  simp only [Replay.Frame.Inside,box] at inside ⊢
  omega

/-- Count the exits strictly earlier than the prefix length. -/
def radius (n : Nat) : Nat :=
  if n ≤ 1289317 then 0 else if n ≤ 2352177 then 1 else if n ≤ 3936457 then 2 else
  if n ≤ 6157549 then 3 else if n ≤ 8292045 then 4 else 5

theorem exact_of (e0 : WestExit w 0 1289317 (-48)) (e1 : WestExit w 1 2352177 40)
    (e2 : WestExit w 2 3936457 50) (e3 : WestExit w 3 6157549 6)
    (e4 : WestExit w 4 8292045 (-10)) (last : Fits w 5 8388608)
    (n : Nat) (hn : n ≤ 8388608) (k : Nat) : Fits w k n ↔ radius n ≤ k := by
  have cut : Fits w k n ↔ (k=0 ∧ n ≤ 1289317) ∨ (k=1 ∧ n ≤ 2352177) ∨
      (k=2 ∧ n ≤ 3936457) ∨ (k=3 ∧ n ≤ 6157549) ∨ (k=4 ∧ n ≤ 8292045) ∨ 5 ≤ k := by
    have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ 5 ≤ k := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|ge
    · simp [e0.horizon]
    · simp [e1.horizon]
    · simp [e2.horizon]
    · simp [e3.horizon]
    · simp [e4.horizon]
    · exact ⟨fun _ => by omega,fun _ => last.weaken ge hn⟩
  rw [cut]
  unfold radius
  repeat' first | omega | split

def slots (k : Nat) : Nat := (10+2*k)*(11+2*k)

def endpoints : List Nat := (List.range 448).map fun i => 1048576+(i+1)*16384

def capacity (r : Nat → Nat) := (endpoints.map fun t => slots (r t)).sum

theorem totals : endpoints.length = 448 ∧ endpoints.head? = some 1064960 ∧
    endpoints.getLast? = some 8388608 ∧
    (List.range 6).map (fun k => endpoints.countP (fun n => radius n == k)) =
      [14,65,97,135,131,6] ∧
    capacity radius = 116092 ∧ capacity (fun _ => 5) = 188160 ∧
    capacity (fun _ => 5) - capacity radius = 72068 := by decide +kernel

theorem slots_mono {a b : Nat} (h : a ≤ b) : slots a ≤ slots b :=
  Nat.mul_le_mul (by omega) (by omega)

theorem optimal_of (r : Nat → Nat) (h : ∀ t ∈ endpoints, radius t ≤ r t) :
    capacity radius ≤ capacity r := by
  unfold capacity
  suffices ∀ ts : List Nat, (∀ t ∈ ts, radius t ≤ r t) →
      (ts.map fun t => slots (radius t)).sum ≤ (ts.map fun t => slots (r t)).sum
      from this endpoints h
  intro ts
  induction ts with
  | nil => intro; exact Nat.le_refl _
  | cons t ts ih =>
    intro step
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (slots_mono (step t (by simp))) (ih (fun i hi => step i (by simp [hi])))

end AtlasFrontier.PilotEight
