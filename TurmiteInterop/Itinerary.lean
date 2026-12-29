module

public import TurmiteInterop.Bridge

/-!
# Recolouring a fixed itinerary

The zero-based rank counts prior departures from one site. This formulation
uses the chronological visits of Atharva Jillhewar and Tim McNamara's
multicolour treatment (see NOTICE.md). Starting tapes may have infinite support.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

variable {w : Word} {s r : State} {X : Nat → Cell} {z : Cell}

/-- Number of visits strictly before the departure at time t. -/
def rank (X : Nat → Cell) (z : Cell) : Nat → Nat
  | 0 => 0
  | t+1 => if z = X t then rank X z t + 1 else rank X z t

/-- A phase fits a site if every departure there prescribes the reference turn. -/
def Fits (w : Word) (s : State) (z : Cell) (a : Nat) : Prop :=
  a < w.turns.length ∧ ∀ t, pos w s t = z →
    letter w ((a + rank (pos w s) z t) % w.turns.length) = letter w (old w s t)

/-- Same starting pose and full position sequence. -/
def Follows (w : Word) (s r : State) : Prop :=
  r.heading = s.heading ∧ pos w r = pos w s

theorem ink_rank (ok : Valid w r) {t : Nat}
    (path : ∀ u, u < t → pos w r u = X u) (z : Cell) :
    ink w r t z = (r.symbols z + rank X z t) % w.turns.length := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt (ok z)).symm
  | succ t ih =>
    have e := path t (by omega)
    rw [next_ink, rank, e]
    have h := ih (fun u hu => path u (by omega))
    split
    next hit =>
      change (ink w r t (pos w r t) + 1) % _ = _
      rw [e, ← hit, h, Nat.mod_add_mod, Nat.add_assoc]
    next => exact h

theorem read_rank (ok : Valid w r) (path : pos w r = X) (t : Nat) :
    old w r t = (r.symbols (X t) + rank X (X t) t) % w.turns.length := by
  change ink w r t (pos w r t) = _
  rw [path]
  exact ink_rank ok (fun u _ => congrFun path u) _

theorem reference (ok : Valid w s) (z : Cell) : Fits w s z (s.symbols z) := by
  refine ⟨ok z, fun t ht => ?_⟩
  rw [read_rank ok rfl t, ht]

theorem direction_inj {d e : Side} (h : neighbour z d = neighbour z e) : d = e := by
  cases d <;> cases e <;> simp [neighbour] at h ⊢ <;> omega

theorem headings (path : Follows w s r) (t : Nat) : dir w r t = dir w s t := by
  cases t with
  | zero => exact path.1
  | succ t =>
    have h := congrFun path.2 (t+1)
    rw [next_pos, next_pos w s, path.2] at h
    exact direction_inj h

theorem turn_inj {d : Side} {a b : Rotor} (e : Parity.turn a d = Parity.turn b d) :
    a = b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

/-- Exactly the product of the sitewise choices, including visits before the tail. -/
theorem follows_iff (ok : Valid w r) (start : r.cell = s.cell) (face : r.heading = s.heading) :
    Follows w s r ↔ ∀ z, Fits w s z (r.symbols z) := by
  constructor
  · intro path z
    refine ⟨ok z, fun t ht => ?_⟩
    have h := headings path (t+1)
    rw [next_dir, next_dir w s, headings path t, read_rank ok path.2, ht] at h
    exact turn_inj h
  · intro fit
    refine ⟨face, funext fun t => ?_⟩
    suffices ∀ u, u ≤ t → pos w r u = pos w s u ∧ dir w r u = dir w s u from
      (this t (Nat.le_refl _)).1
    induction t with
    | zero =>
      intro u hu
      obtain rfl : u = 0 := by omega
      exact ⟨start, face⟩
    | succ t ih =>
      intro u hu
      by_cases h : u ≤ t
      · exact ih u h
      obtain rfl : u = t+1 := by omega
      obtain ⟨eq,hd⟩ := ih t (Nat.le_refl _)
      have a : dir w r (t+1) = dir w s (t+1) := by
        rw [next_dir, next_dir w s, hd]
        change Parity.turn (letter w (ink w r t (pos w r t))) _ = _
        rw [eq, ink_rank (X := pos w s) ok (fun i hi => (ih i (by omega)).1),
            (fit _).2 t rfl]
      exact ⟨by rw [next_pos, next_pos w s, eq, a], a⟩

/-- Unrestricted machine observation equivalence with the full read retained. -/
theorem observed_iff {n p : Nat} {v : Cell} (len : w.turns.length = n+1) (ok : Valid w s) :
    Observed (machine w n) (encode s n) p (point v) ↔ ∃ A, Repeats w s A p v := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,fun t ht => ?_⟩
    obtain ⟨d,a,z⟩ := h t ht
    rw [run_eq len ok, run_eq len ok] at d a z
    change point (pos w s (t+p)) = Steady.shift (point (pos w s t)) (point v) at z
    rw [← point_shift] at z
    have e := congrArg Fin.val a
    rw [reading len (valid_walk ok _), reading len (valid_walk ok _)] at e
    refine ⟨congrArg pair z, ?_, e⟩
    change heading (dir w s (t+p)) = heading (dir w s t) at d
    revert d
    cases dir w s (t+p) <;> cases dir w s t <;> decide
  · rintro ⟨A,h⟩
    refine ⟨A,fun t ht => ?_⟩
    obtain ⟨z,d,a⟩ := h t ht
    rw [run_eq len ok, run_eq len ok]
    refine ⟨congrArg heading d, Fin.ext ?_, (congrArg point z).trans (point_shift v _)⟩
    rw [reading len (valid_walk ok _), reading len (valid_walk ok _)]
    exact a

end TurmiteInterop.Itinerary
