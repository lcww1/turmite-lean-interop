import Cohort.Projections
namespace AtlasCohort
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

/-- All binary suffixes of length at most n, including the empty word. -/
def suffixes : Nat → List (List TurmiteLean.Rotor)
  | 0 => [[]]
  | n+1 =>
    let rest := suffixes n
    [] :: (rest.map (.left :: ·) ++ rest.map (.right :: ·))

theorem mem_suffixes (s : List TurmiteLean.Rotor) (n : Nat) :
    s ∈ suffixes n ↔ s.length ≤ n := by
  induction n generalizing s with
  | zero => simp [suffixes]
  | succ n ih =>
    cases s with
    | nil => simp [suffixes]
    | cons a rest =>
      cases a <;> simp [suffixes,ih]

def Family.rows (f : Family) :=
  (suffixes (16 - f.entry.opening.turns.length)).map f.extend

def direct := families.flatMap Family.rows
def shorter := projections.map Projection.row
def cohort := direct ++ shorter

theorem geometry (r : Row) (mem : r ∈ cohort) : r.Geometry := by
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨f,_,x⟩ := List.mem_flatMap.mp h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp x
    exact f.extension s
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact d.geometry

def Row.flex (r : Row) := rotationTest r.ant r.m
def Row.turns (r : Row) := r.literal.turns

/-- Test repetition only at proper divisors of the literal length. -/
def primitive (w : List TurmiteLean.Rotor) : Bool :=
  !(List.range w.length).any (fun d =>
    d != 0 && w.length % d == 0 &&
      (List.replicate (w.length / d) (w.take d)).flatten == w)

def Row.primitive (r : Row) := AtlasCohort.primitive r.turns

def code (xs : List TurmiteLean.Rotor) : Nat :=
  xs.foldl (fun n c => 2*n + (if c == .left then 0 else 1)) 1

/-- A bit set indexed by a code of the literal spelling. Only the implication
from distinct codes to distinct words is needed. -/
def freshCodes : List Nat → Nat → Bool
  | [], _ => true
  | a::xs, seen => !seen.testBit a && freshCodes xs (seen ||| (1 <<< a))

theorem freshCodes_sound {xs : List Nat} {seen : Nat} (ok : freshCodes xs seen = true) :
    xs.Nodup ∧ ∀ a ∈ xs, seen.testBit a = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,free⟩ := ih tail
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not] at free
    refine ⟨List.nodup_cons.mpr ⟨fun mem => (free _ mem).2 rfl,nd⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | mem
    · simpa using ha
    · exact (free _ mem).1

theorem distinct_of_codes {words : List (List TurmiteLean.Rotor)}
    (ok : freshCodes (words.map code) 0 = true) : words.Nodup := by
  have nd := (freshCodes_sound ok).1
  have p := List.pairwise_map.mp nd
  exact p.imp (fun ne eq => ne (congrArg code eq))

/-- Primitivity means absence of a decomposition into two or more copies. -/
theorem primitive_iff (w : TurmiteLean.Highways.Word) :
    primitive w.turns = true ↔
      ¬ ∃ b : TurmiteLean.Highways.Word, ∃ k, 2 ≤ k ∧
        TurmiteLean.Highways.Short.blocks b k = w.turns := by
  let pass := fun d : Nat => d != 0 && w.turns.length % d == 0 &&
    (List.replicate (w.turns.length / d) (w.turns.take d)).flatten == w.turns
  have test (d : Nat) : pass d = true ↔
      d ≠ 0 ∧ w.turns.length % d = 0 ∧
      (List.replicate (w.turns.length / d) (w.turns.take d)).flatten = w.turns := by
    simp [pass,and_assoc]
  change (!(List.range w.turns.length).any pass) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  apply not_congr
  constructor
  · rintro ⟨d,hd,h⟩
    have lt := List.mem_range.mp hd
    obtain ⟨pos,div,eq⟩ := (test d).mp h
    have len : (w.turns.take d).length = d := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
    refine ⟨⟨w.turns.take d,List.length_pos_iff.mp (by omega)⟩,w.turns.length/d,?_,eq⟩
    have dv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero div)
    by_cases z : w.turns.length / d = 0
    · rw [z,Nat.zero_mul] at dv; omega
    by_cases o : w.turns.length / d = 1
    · rw [o,Nat.one_mul] at dv; omega
    have positive := Nat.pos_of_ne_zero z
    omega
  · rintro ⟨b,k,big,eq⟩
    have pos := List.length_pos_iff.mpr b.nonempty
    have len : w.turns.length = k*b.turns.length := by
      rw [← eq,TurmiteLean.Highways.Short.length_blocks]
    have take : w.turns.take b.turns.length = b.turns := by
      rw [← eq]
      cases k with
      | zero => omega
      | succ k => simp [TurmiteLean.Highways.Short.blocks,List.replicate_succ]
    refine ⟨b.turns.length, List.mem_range.mpr ?_,(test _).mpr ⟨by omega,?_,?_⟩⟩
    · rw [len]
      have := Nat.mul_le_mul_right b.turns.length big
      omega
    · rw [len,Nat.mul_mod_left]
    · rw [len,Nat.mul_div_cancel _ pos,take]
      exact eq

end AtlasCohort
