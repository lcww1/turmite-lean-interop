import Cohort.Primitive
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

end AtlasCohort
