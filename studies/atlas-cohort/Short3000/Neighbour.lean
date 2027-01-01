import Short3000.RegionLLRLRLLLLRLRRR
import Short2500.Gap

/-! One changed turn, opposite drift. Each offset in the comparison
is relative to the walk's own observational onset. -/
namespace AtlasFrontier.Short3000.Neighbour
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle LLRLRLLLLRLRRR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem one_turn :
    Short2500.LLRLRLLLLRLRLR.band.word.turns.take 12 = band.word.turns.take 12 ∧
    Short2500.LLRLRLLLLRLRLR.band.word.turns.drop 12 = [.left,.right] ∧
    band.word.turns.drop 12 = [.right,.right] ∧
    Short2500.LLRLRLLLLRLRLR.band.drift = (-2,2) ∧ band.drift = (2,-2) :=
  by decide +kernel

def clashes (W : Panel) := sites.filter fun z => decide (W.Inside z)

/-- The west edge drops two columns in three moves. The four conflicts
are at x = 23 or x = 24, so none remains in the fourth window. -/
theorem columns :
    Hull band.word 2909442 264 plan[0].box ∧ Hull band.word 2909443 264 plan[1].box ∧
    Hull band.word 2909444 264 plan[1].box ∧ Hull band.word 2909445 264 window ∧
    clashes plan[0].box = [(23,-106),(24,-106),(23,-105),(24,-105)] ∧
    clashes plan[1].box = [(24,-106),(24,-105)] ∧ clashes window = [] := by
  have twice := traced.twice proved.events
  have middle := (Profile.sound (g := plan[1]) (B := broad) twice (by decide +kernel)).2.2
  exact ⟨((Profile.sound (g := plan[0]) (B := broad) twice (by decide +kernel)).2.2
      0 (by decide) (by decide)).1,
    (middle 1 (by decide) (by decide)).1,(middle 2 (by decide) (by decide)).1,
    ((Profile.sound (g := plan[2]) (B := broad) twice (by decide +kernel)).2.2
      3 (by decide) (by decide)).1,by decide +kernel⟩

def Old (m i : Nat) := Short2500.LLRLRLLLLRLRLR.Pass m (2261509+i)
def New (m i : Nat) := Good band.word (2909442+i) (264*m) (scale (2,-2) m)

theorem all_after (m i : Nat) (hm : 0 < m) : New m i ↔ 3 ≤ i := by
  unfold New
  rw [show band.word = claim.word from rfl,spectrum]
  change 2909445 ≤ 2909442+i ∧ 0 < 264*m ∧ 264 ∣ 264*m ∧
    scale (2,-2) m = scale (2,-2) (264*m/264) ↔ _
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 264)]
  exact ⟨fun h => by omega,fun h => ⟨by omega,by omega,⟨m,rfl⟩,rfl⟩⟩

theorem old_only (m i : Nat) (hm : 0 < m) :
    Old m i ∧ ¬ New m i ↔ m = 1 ∧ i = 2 := by
  rw [Old,Short2500.LLRLRLLLLRLRLR.schedule _ _ hm,all_after _ _ hm]
  omega

theorem new_only (m i : Nat) (hm : 0 < m) :
    New m i ∧ ¬ Old m i ↔
      (m = 1 ∧ 88 ≤ i ∧ i < 220) ∨ (2 ≤ m ∧ m < 10 ∧ 3 ≤ i ∧ i < 220) ∨
      (10 ≤ m ∧ 3 ≤ i ∧ i < 222) := by
  rw [Old,Short2500.LLRLRLLLLRLRLR.schedule _ _ hm,all_after _ _ hm]
  omega

end AtlasFrontier.Short3000.Neighbour
