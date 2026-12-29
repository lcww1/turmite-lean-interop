import Cohort.Distinct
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

end AtlasCohort
