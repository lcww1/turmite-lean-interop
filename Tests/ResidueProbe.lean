module

public import Tests.VisitResidues
public import TurmiteInterop.ResidueProbe
public import TurmiteInterop.VisitMass

@[expose] public section
namespace TurmiteInterop.Tests.ResidueProbe
open Itinerary Itinerary.Residue VisitResidues
set_option autoImplicit false

/-- A marked cell wraps from one to zero. The extra site (-4,0) is
unvisited. A single test at distance two excludes both proper divisors
of four. The associated count function has period four. -/
theorem seeded (n : Nat) :
    Preserves (visits (block (pos w marked) 0 1) (4,0)) (1,0) n ↔ 4 ∣ n := by
  have odd := from_boards (w:=w) (s:=marked) (N:=0) (n:=1) (v:=(4,0))
    (z:=(0,0)) (sites:=[(-4,0),(0,0)]) (by decide)
    (by intro i hi;rw [show i=0 by omega];decide)
  have even := from_boards (w:=w) (s:=marked) (N:=0) (n:=1) (v:=(4,0))
    (z:=(2,0)) (sites:=[]) (by decide)
    (by intro i hi;rw [show i=0 by omega];decide)
  refine count_period (d:=4) (g:=(1,0)) rfl (by decide) ?_ n
  intro t ht dvd lt
  have divides : t ∣ 2 := by
    have cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases cases with rfl|rfl|rfl <;> first | decide | exact (absurd dvd (by decide))
  refine ⟨2,(0,0),2,divides,?_⟩
  change visits (block (pos w marked) 0 1) (4,0) (0,0) % w.turns.length ≠
    visits (block (pos w marked) 0 1) (4,0) (2,0) % w.turns.length
  rw [odd,even]
  decide +kernel

/-- Negative direction, repeated representatives, nontrivial modulus and
no visit bound. The exact counts eight and five differ in residue. -/
theorem negative (n : Nat) :
    Preserves (visits (List.replicate 8 (0,0) ++ List.replicate 5 (-1,0))
      (-2,0)) (-1,0) n ↔ 2 ∣ n := by
  refine count_period (d:=2) (g:=(-1,0)) rfl (by decide) ?_ n
  intro t ht dvd lt
  exact ⟨1,(0,0),4,by rw [show t = 1 by omega];decide,by decide +kernel⟩

/-- A length coprime to the span needs no endpoint evidence.
This example also checks the vertical coordinate and a negative sign. -/
theorem vertical {xs : List Cell} (len : xs.length = 13) (n : Nat) :
    Preserves (visits xs (0,-8)) (0,-1) n ↔ 8 ∣ n := by
  refine count_period_of_mass (xs:=xs) (v:=(0,-8)) (d:=8) (g:=(0,-1)) rfl (by decide) ?_ n
  intro t ht _ lt h
  rw [len] at h
  omega

end TurmiteInterop.Tests.ResidueProbe
