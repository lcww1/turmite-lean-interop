module
public import TurmiteInterop.ComparisonCost

/-! Covers arithmetic only. Concrete mismatch certificates are separate. -/
@[expose] public section
namespace TurmiteInterop.Tests
open Itinerary.Residue

example : maxima 42 22280 = [21] := by decide
example : maxima 8 780 = [4] := by decide
example : maxima 18 6264 = [6,9] := by decide
example : maxima 11 10 = [] := by decide
example : maxima 1 0 = [] := by decide
example : maxima 12 0 = [4,6] := by decide
example : Covers 18 6264 [9,12] := by rw [covers_iff];decide
example : ¬ Covers 18 6264 [18,9] := by rw [covers_iff];decide
example {ks : List Nat} (h : Covers 18 6264 ks) : 2 ≤ ks.length :=
  (optimal 18 6264).2 ks h

end TurmiteInterop.Tests
