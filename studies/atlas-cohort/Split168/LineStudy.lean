import Split168
import LastFailure.Residues
import Opposite.Incoming

/-! Two distinct ways a line can repeat. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
attribute [local irreducible] orbit

namespace LastFailure.LLRL

theorem incoming : Clash.Span band.word 256284 384 (4,4) (-37,50) 256318 256470 0 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro S late j x y
  rw [pairs S j late]
  simp [Prod.ext_iff]
  omega

theorem outgoing : Clash.Span band.word 256284 384 (4,4) (-33,54) 256702 256854 2 0 := by
  refine ⟨by decide,by decide,?_⟩
  intro S late j x y
  rw [pairs S j late]
  simp [Prod.ext_iff]
  omega

/-- The first gap contains both comparisons at the same start. Their
copy-zero windows are separated by exactly one lag. -/
theorem together (S j : Nat) (late : 256284 ≤ S) :
    Clash band.word S 384 (4,4) j (-37,50) 0 2 ↔
      Clash band.word S 384 (4,4) (j+1) (-33,54) 2 0 :=
  (incoming.linked ((starts _).mpr (by decide)) outgoing).2.2.2 S late j

end LastFailure.LLRL

namespace Short19.LRLLRRL

/-- This time the displacement is only a fifth of a test displacement.
A single pair of samples per site at the first pass predicts every
subsequent discrepancy on the ray. -/
theorem ray (n : Nat) :
    let u := shift (2,-2) n (45,-27)
    let x := (orbit band.word 192732).symbols u
    let y := (orbit band.word 193572).symbols (shift (10,-10) 1 u)
    ∀ S, 192732 ≤ S → ∀ j i k, Clash band.word S 840 (10,-10) j u i k ↔
      x ≠ y ∧ 192815+168*n ≤ S+840*j ∧ S+840*j < 192859+168*n ∧ i = x ∧ k = y :=
  first_mark.predict start_five
    (show Translation.Positions band.word (2,-2) 168 192732 from
      fun t ht => congrArg Reading.cell (proved.events t (by change 192632 ≤ t;omega))) n

end Short19.LRLLRRL
end AtlasFrontier
