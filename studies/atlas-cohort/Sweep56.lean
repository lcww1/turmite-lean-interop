import Sweep56.Core
import Sweep56.Early
import Sweep56.Copies
import Sweep56.Birth

/-! From blank, the exceptional northwest site lasts for 1,376,935 clocks.
The 77 transitions starting immediately before its loss can be classified
in all four orders. Compare four translated observations of length eight. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

theorem lifetime (t : Nat) :
    Extreme false true (Reached word t) (-309,602) ↔
    57355281 ≤ t ∧ t < 58732216 := by
  have one := ((Switch56.each false true (-309,602) 1).mp (by decide +kernel)).2
  have loss := ((Loss56.away false true (-309,602)).mpr ⟨rfl,rfl,rfl⟩).2
  exact lifetime_one one visit (by decide) Loss56.starts.1 loss t

theorem initial : Start := by
  obtain ⟨t,ht,e⟩ := ((Switch56.each false true (-522,271) 3).mp (by decide +kernel)).1.1
  exact ⟨Loss56.starts.1,Loss56.starts.2,t,by omega,e⟩

theorem trace : Exact := read Loss56.state58731520

theorem northwest (i : Nat) (hi : i ≤ 77) (z : Cell) :
    Extreme false true (seen i) z ↔
    z = tip i ∨ (z = lowerSite ∧ i < 77) ∨ fixed z :=
  front initial trace i hi z

theorem unchanged (i : Nat) (hi : i ≤ 77)
    (sx sy : Bool) (side : ¬ (sx = false ∧ sy = true)) (z : Cell) :
    Extreme sx sy (seen i) z ↔ Extreme sx sy (seen 0) z :=
  other initial trace i hi sx sy side z

theorem every_step (i : Nat) (hi : i < 77)
    (sx sy : Bool) (z : Cell) :
    ((Extreme sx sy (seen i) z ∧ ¬ Extreme sx sy (seen (i+1)) z) ↔
      sx = false ∧ sy = true ∧ i+1 ∈ times ∧ (z = tip i ∨ i+1 = 77 ∧ z = lowerSite)) ∧
    ((¬ Extreme sx sy (seen i) z ∧ Extreme sx sy (seen (i+1)) z) ↔
      sx = false ∧ sy = true ∧ i+1 ∈ times ∧ z = tip (i+1)) :=
  changes initial trace i hi sx sy z

theorem when_changed (i : Nat) (hi : i < 77) :
    (∃ sx sy z, ¬ (Extreme sx sy (seen i) z ↔ Extreme sx sy (seen (i+1)) z)) ↔
    i+1 ∈ times :=
  change_iff initial trace i hi

theorem lag24 (t : Nat) (lo : 58732212 ≤ t) (hi : t ≤ 58732279) :
    let p := pos word blank (t+24) = shift (-4,0) (pos word blank t)
    let d := dir word blank (t+24) = dir word blank t
    let c := old word blank (t+24) = old word blank t
    (p ↔ 58732213 ≤ t ∧ t ≤ 58732278) ∧
    (p ∧ d ↔ 58732214 ≤ t ∧ t ≤ 58732278) ∧
    (p ∧ d ∧ c ↔ 58732214 ≤ t ∧ t ≤ 58732278 ∧
       t ≠ 58732270 ∧ t ≠ 58732274 ∧ t ≠ 58732278) :=
  windows trace t lo hi

theorem observations (k j : Nat) (hk : k < 4) (hj : j < 8) :
    sample (walk word blank (58732214+24*k+j)) =
      translate k (sample (walk word blank (58732214+j))) :=
  same_trace trace k j hk hj

theorem losses (k : Nat) (hk : k < 4) :
    let t := 58732219 + 24*k
    pos word blank t = source k ∧ old word blank t = 3 ∧
    source k ≠ remote k ∧
    ∀ sx sy z, (Extreme sx sy (Reached word t) z ∧ ¬ Extreme sx sy (Reached word (t+1)) z) ↔
      sx = false ∧ sy = true ∧ (z = remote k ∨ k = 3 ∧ z = source k) :=
  different_losses initial trace k hk

end AtlasFrontier.SwitchGuard.Row56
