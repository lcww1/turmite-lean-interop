import GapTypes.Four
import GapTypes.Unequal
import LastFailure.Seven

/-! Successful starts for some positive lag, some displacement and some
rectangle. All statements assume the proposed entrance on its full sweep. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev Possible (w : Word) (S : Nat) := ∃ q v, Good w S q v

theorem Spectrum.query {w : Word} {T p : Nat} {d : Cell} {rows : List Row}
    (c : Spectrum w T p d) (h : Correct w T p d rows) (S : Nat) :
    Possible w S ↔ T ≤ S ∧ accepts p rows (S-T) = true := by
  rw [Possible,c.any]
  by_cases le : T ≤ S
  · rw [← h.query,Nat.add_sub_of_le le]
  · simp [le]

namespace Unequal

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

variable (hit : Arrival 24184077)
include hit

theorem starts (S : Nat) : Possible band.word S ↔
    (24185270 ≤ S ∧ S ≤ 24185535) ∨ (24185544 ≤ S ∧ S ≤ 24185645) ∨ 24186184 ≤ S := by
  rw [(spectrum hit).query (schedule hit)]
  simp [accepts,rows]
  omega

theorem gaps (S : Nat) : Gap (Possible band.word) 24184077 S ↔
    S ∈ [24185536,24185646] := by
  rw [(spectrum hit).gaps (schedule hit)]
  have eq : Gaps.starts (threshold rows) 24184077 928 = [24185536,24185646] := by decide +kernel
  rw [eq]

theorem last : ¬ Possible band.word 24186183 ∧ ∀ S, 24186183 < S → Possible band.word S :=
  (spectrum hit).last (n := 2106) (schedule hit) (by decide +kernel)

end Unequal

namespace Four

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

variable (hit : Arrival 43314596)
include hit

theorem starts (S : Nat) : Possible band.word S ↔
    (43314598 ≤ S ∧ S ≤ 43314867) ∨ (43314904 ≤ S ∧ S ≤ 43315177) ∨
    (43315214 ≤ S ∧ S ≤ 43315487) ∨ (43315524 ≤ S ∧ S ≤ 43315797) ∨ 43315834 ≤ S := by
  rw [(spectrum hit).query (schedule hit)]
  simp [accepts,rows]
  omega

theorem gaps (S : Nat) : Gap (Possible band.word) 43314596 S ↔
    S ∈ [43314868,43315178,43315488,43315798] := by
  rw [(spectrum hit).gaps (schedule hit)]
  have eq : Gaps.starts (threshold rows) 43314596 310 =
      [43314868,43315178,43315488,43315798] := by decide +kernel
  rw [eq]

theorem last : ¬ Possible band.word 43315833 ∧ ∀ S, 43315833 < S → Possible band.word S :=
  (spectrum hit).last (n := 1237) (schedule hit) (by decide +kernel)

end Four

namespace Seven

theorem primitive : AtlasCohort.primitive band.word.turns = true := by decide +kernel

theorem spectrum {T} (hit : Arrival T) : Spectrum band.word T 404 band.drift := by
  obtain ⟨walk,inv,tr⟩ := evidence hit
  exact spectrum_of_entry hit inv (by decide) (by decide +kernel) tr
    (by decide) (by decide) walk (by decide +kernel)

variable (hit : Arrival 75970884)
include hit

theorem any_lag (S : Nat) : Possible band.word S ↔
    75971286 ≤ S ∧ (75974114 ≤ S ∨ (S-75970884)%404 < 104 ∨ 402 ≤ (S-75970884)%404) := by
  rw [(spectrum hit).query (schedule hit)]
  simp [accepts,rows]
  omega

theorem gaps (S : Nat) : Gap (Possible band.word) 75970884 S ↔
    S ∈ [75971392,75971796,75972200,75972604,75973008,75973412,75973816] := by
  rw [← seven hit,(spectrum hit).gaps (schedule hit),Gaps.spec (by decide : 0 < 404) (schedule hit).heights]

theorem last_any : ¬ Possible band.word 75974113 ∧ ∀ S, 75974113 < S → Possible band.word S :=
  (spectrum hit).last (n := 3229) (schedule hit) (by decide +kernel)

end Seven
end AtlasFrontier.LastFailure
