import Short30.Transport
import Short38.LLRRLRLRRLL
import Short30.LLRRLRLRRLLR

/-! Appending R preserves an entire suffix of readings up to a phase
and a half-turn but changes the answer to the rectangle test. -/
namespace AtlasFrontier.Short30.Period46
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Replay LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev old := Short38.LLRRLRLRRLL.band
abbrev new := LLRRLRLRRLLR.band

theorem aligned (i : Nat) :
    (orbit new.word (54889+i)).observe = half (-1,-9) (orbit old.word (12275+i)).observe := by
  apply extend_half (p := 46) (d := (1,1)) (by decide)
  · exact fun k hk => Short38.LLRRLRLRRLL.proved.events k (show 12247 ≤ k by omega)
  · exact LLRRLRLRRLLR.proved.events
  · exact checkHalf_sound (s := 28) (p := 46) (c := (-1,-9)) Short38.LLRRLRLRRLL.seg12247
      LLRRLRLRRLLR.seg54889 (by decide +kernel)

/-- At the preceding departure even the two symbols differ. -/
theorem previous :
    (orbit old.word 12274).observe.symbol = 6 ∧
    (orbit new.word 54888).observe.symbol = 7 := by
  open Short38.LLRRLRLRRLL in
    have prior := seg12247.append (Frame.run_sound
      (show grid.run (ant band) 27 at12247 = some ((grid.run (ant band) 27 at12247).getD initial)
       by decide +kernel))
    change (orbit band.word (12247+27)).observe.symbol = 6 ∧ _
    rw [reading_at prior,reading_at LLRRLRLRRLLR.seg54888]
    decide +kernel

def passes (w : Word) (t : Nat) := ∃ q v, Good w t q v

theorem clocks (i : Nat) :
    (passes old.word (12275+i) ↔ 5 ≤ i) ∧
    (passes new.word (54889+i) ↔ 51 ≤ i) := by
  have a : passes old.word (12275+i) ↔ 12280 ≤ 12275+i :=
    Short38.LLRRLRLRRLL.proved.any_rectangle _
  have b : passes new.word (54889+i) ↔ 54940 ≤ 54889+i :=
    LLRRLRLRRLLR.proved.any_rectangle _
  rw [a,b]
  omega

theorem disagreement (i : Nat) :
    (passes old.word (12275+i) ∧ ¬ passes new.word (54889+i)) ↔ 5 ≤ i ∧ i < 5+46 := by
  rw [(clocks i).1,(clocks i).2]
  omega

/-- A test of the future readings alone, invariant under half-turns,
cannot characterise rectangle success at a specified start. This holds
even for blank walks under primitive rules with a translating period 46.
The rule, earlier history and unobserved cells are not inputs to P. -/
theorem no_future_test :
    ¬ ∃ P : (Nat → Reading) → Prop,
      (∀ c x, P (fun i => half c (x i)) ↔ P x) ∧
      ∀ (w : Word) (t : Nat) (d : Cell), AtlasCohort.primitive w.turns = true → d ≠ (0,0) →
        Translation.Events w d 46 t →
        (P (fun i => (orbit w (t+i)).observe) ↔ passes w t) := by
  rintro ⟨P,invariant,correct⟩
  have a := correct old.word 12280 (1,1) Short38.LLRRLRLRRLL.proved.primitive (by decide)
    (fun k hk => Short38.LLRRLRLRRLL.proved.events k (show 12247 ≤ k by omega))
  have b := correct new.word 54894 (-1,-1) LLRRLRLRRLLR.proved.primitive (by decide)
    (fun k hk => LLRRLRLRRLLR.proved.events k (show 54889 ≤ k by omega))
  obtain ⟨yes,no⟩ := (disagreement 5).mpr (by decide)
  apply no
  apply b.mp
  have same : (fun i => (orbit new.word (54894+i)).observe) =
      fun i => half (-1,-9) (orbit old.word (12280+i)).observe := by
    funext i
    simpa only [← Nat.add_assoc] using aligned (5+i)
  rw [same]
  exact (invariant (-1,-9) (fun i => (orbit old.word (12280+i)).observe)).mpr (a.mpr yes)

open Rectangle

open Short38.LLRRLRLRRLL in
theorem old_hull : Hull old.word 12280 46 ⟨14,2,6,5⟩ := by
  have walk : Path old.word 12247 46 path := trace_sound seg12247 (by decide +kernel)
  exact ((Profile.sound (g := plan[2]) (B := broad) (walk.twice proved.events)
    (by decide +kernel)).2.2 33 (by decide) (by decide)).1

def panel : Panel := ⟨-20,-15,6,5⟩

open LLRRLRLRRLLR in
theorem new_hull : Hull new.word 54894 46 panel := by
  have walk : Path new.word 54889 46 path := trace_sound seg54889 (by decide +kernel)
  exact ((Profile.sound (g := plan[1]) (B := broad) (walk.twice proved.events)
    (by decide +kernel)).2.2 5 (by decide) (by decide)).1

open LLRRLRLRRLLR in
theorem hidden (z : Cell) (inside : panel.Inside z) (t : Nat) (ht : 54889 ≤ t) :
    discrepancy new.word new.drift 46 t z ↔ z = (-16,-11) ∨ z = (-15,-11) := by
  have sw : Sweep broad band.drift z := by
    refine ⟨z,0,?_,by simp⟩
    simp only [Panel.Inside,panel,broad] at inside ⊢
    omega
  have off : z ≠ (-16,-10) := by
    rintro rfl
    exact (by decide : ¬ panel.Inside (-16,-10)) inside
  refine (contents proved.events conflicts sw ht).trans ?_
  simp [sites,off]

theorem unread (z : Cell) (corner : z = (-16,-11) ∨ z = (-15,-11))
    (t : Nat) (ht : 54889 ≤ t) : (orbit new.word t).cell ≠ z := by
  have inside : panel.Inside z := by rcases corner with rfl|rfl <;> decide
  exact missed LLRRLRLRRLLR.proved.events ht ((hidden z inside t ht).mpr corner)

end AtlasFrontier.Short30.Period46
