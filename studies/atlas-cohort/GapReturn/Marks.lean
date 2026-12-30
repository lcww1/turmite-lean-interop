import GapReturn.Four

/-! Entrance-cell forms of the ray tests. One successful start a full lag
later suffices to remove every positive copy of the corresponding ray. -/
namespace AtlasFrontier.LastFailure.Four
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000
attribute [local irreducible] orbit

variable {T : Nat} (hit : Arrival T)
include hit

theorem mark40 (left : Works T 40 4493) (right : Works T 40 4648)
    (later : Works T 40 16894) :
    Failed T 40 4494 4648 ↔ ¬ BlankAt T (81,-323) := by
  rw [gap40 hit left right]
  exact not_congr (direct hit (i := 4494) (B := ⟨-45,-453,127,131⟩) (by decide)
    (by decide +kernel) (by decide) (by decide) later)

theorem mark41first (left : Works T 41 4803) (right : Works T 41 4960)
    (later : Works T 41 17514) (last : Works T 41 17668) :
    Failed T 41 4804 4960 ↔ ¬ BlankAt T (87,-327) ∨
      (¬ BlankAt T (87,-326) ∧ ¬ BlankAt T (88,-327)) := by
  rw [gap41first hit left right]
  have a := direct hit (m := 41) (i := 4804) (B := ⟨-42,-459,130,134⟩) (z := (87,-327))
    (by decide) (by decide +kernel) (by decide) (by decide) later
  have b := direct hit (m := 41) (i := 4804) (B := ⟨-42,-459,130,134⟩) (z := (87,-326))
    (by decide) (by decide +kernel) (by decide) (by decide) later
  have c := direct hit (m := 41) (i := 4958) (B := ⟨-41,-461,130,135⟩) (z := (88,-327))
    (by decide) (by decide +kernel) (by decide) (by decide) last
  rw [a,b,c]

theorem mark41second (left : Works T 41 5231) (right : Works T 41 5268)
    (later : Works T 41 17942) :
    Failed T 41 5232 5268 ↔ ¬ BlankAt T (91,-329) := by
  rw [gap41second hit left right]
  exact not_congr (direct hit (i := 5232) (B := ⟨-38,-464,130,136⟩) (by decide)
    (by decide +kernel) (by decide) (by decide) later)

end AtlasFrontier.LastFailure.Four
