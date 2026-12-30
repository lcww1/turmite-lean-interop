import Short30.Half
import Short16.LLRRLRLRRLLL

/-! Two primitive rules of length twelve that differ only at their
last letter. The half-turn preserves the reading sequence from
the comparison times onward. The rectangle verdict differs for
one full period, even when any positive lag is allowed. -/
namespace AtlasFrontier.Short16.Period46
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short30 LastFailure TurmiteInterop.Replay
open Short30.Period46 (old passes)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] orbit

abbrev left := LLRRLRLRRLLL.band
abbrev right := Short30.LLRRLRLRRLLR.band

theorem words :
    left.word.turns = old.word.turns ++ [.left] ∧
    right.word.turns = old.word.turns ++ [.right] ∧
    left.word.turns.length = 12 ∧ right.word.turns.length = 12 ∧
    AtlasCohort.primitive left.word.turns = true ∧ AtlasCohort.primitive right.word.turns = true :=
  ⟨rfl,rfl,rfl,rfl,LLRRLRLRRLLL.proved.primitive,Short30.LLRRLRLRRLLR.proved.primitive⟩

theorem aligned (i : Nat) :
    (orbit right.word (54889+i)).observe = half (4,18) (orbit left.word (122477+i)).observe := by
  apply extend_half (p := 46) (d := (1,1)) (by decide)
  · exact fun k hk => LLRRLRLRRLLL.proved.events k (show 122448 ≤ k by omega)
  · exact Short30.LLRRLRLRRLLR.proved.events
  · exact checkHalf_sound (s := 29) (p := 46) (c := (4,18)) LLRRLRLRRLLL.seg122448
      Short30.LLRRLRLRRLLR.seg54889 (by decide +kernel)

private theorem twice (c d : Cell) (x : Reading) :
    half c (half d x) = translate (c.1-d.1,c.2-d.2) 1 x := by
  have back (h : Side) : opposite (opposite h) = h := by cases h <;> rfl
  simp [half,back,translate,shift,Prod.ext_iff]
  omega

theorem translated (i : Nat) :
    (orbit left.word (122477+i)).observe =
      translate (5,27) 1 (orbit old.word (12275+i)).observe := by
  have z := congrArg (half (4,18)) ((aligned i).symm.trans (Short30.Period46.aligned i))
  rw [twice,twice] at z
  have zero (x : Reading) : translate (0,0) 1 x = x := by
    cases x
    simp [translate,shift]
  change translate (0,0) 1 _ = translate (5,27) 1 _ at z
  rw [zero] at z
  exact z

/-- The only rule letter on which the two twelve-letter rules differ
is never consulted on the aligned tails. -/
theorem unseen (i : Nat) :
    (orbit left.word (122477+i)).observe.symbol < 11 ∧
    (orbit right.word (54889+i)).observe.symbol < 11 := by
  have v : Memory.Valid old.word (orbit old.word (12275+i)) := by
    rw [← Memory.walk_blank]
    exact Memory.valid_walk (Memory.valid_blank _) _
  rw [aligned,translated]
  exact ⟨v _,v _⟩


open LLRRLRLRRLLL in
theorem previous :
    (orbit left.word 122476).observe.symbol = 6 ∧
    (orbit right.word 54888).observe.symbol = 7 := by
  refine ⟨?_,Short30.Period46.previous.2⟩
  have prior := seg122448.append (Frame.run_sound
    (show grid.run (ant band) 28 at122448 = some ((grid.run (ant band) 28 at122448).getD initial)
      by decide +kernel))
  change (orbit band.word (122448+28)).observe.symbol = 6
  rw [reading_at prior]
  decide +kernel

def panel : Panel := ⟨19,29,6,5⟩

open LLRRLRLRRLLL in
theorem hull : Rectangle.Hull left.word 122482 46 panel := by
  have path_ok : Path left.word 122448 46 path := trace_sound seg122448 (by decide +kernel)
  exact ((Profile.sound (g := plan[3]) (B := broad) (path_ok.twice proved.events)
    (by decide +kernel)).2.2 34 (by decide) (by decide)).1

theorem clean (z : Cell) (inside : panel.Inside z) :
    ¬ discrepancy left.word left.drift 46 122482 z := by
  obtain ⟨W,r⟩ : Good left.word 122482 46 left.drift :=
    (LLRRLRLRRLLL.proved.rectangle 122482).mpr (by decide +kernel)
  have cover := hull.minimal _ (Rectangle.panel_closed W) r.inside z inside
  exact fun bad => bad ((r.propagate_all 1 0 (by decide)).field z
    ⟨z,0,cover,(shift_zero _ _).symm⟩)

theorem conflict_pair (z : Cell) (inside : Short30.Period46.panel.Inside z) :
    discrepancy right.word right.drift 46 54894 z ↔ z = (-16,-11) ∨ z = (-15,-11) :=
  Short30.Period46.hidden z inside 54894 (by decide)

theorem clocks (i : Nat) :
    (passes left.word (122477+i) ↔ 5 ≤ i) ∧
    (passes right.word (54889+i) ↔ 51 ≤ i) := by
  have a : passes left.word (122477+i) ↔ 122482 ≤ 122477+i :=
    LLRRLRLRRLLL.proved.any_rectangle _
  exact ⟨a.trans (by omega),(Short30.Period46.clocks i).2⟩

theorem disagreement (i : Nat) :
    (passes left.word (122477+i) ∧ ¬ passes right.word (54889+i)) ↔ 5 ≤ i ∧ i < 5+46 := by
  rw [(clocks i).1,(clocks i).2]
  omega

/-- Fix the alphabet size and the first eleven letters. Even invariance
under this one rotation, about the lattice point (2,9), is enough. -/
theorem no_future_test :
    ¬ ∃ P : (Nat → Reading) → Prop,
      (∀ x, P (fun i => half (4,18) (x i)) ↔ P x) ∧
      ∀ (w : Word) (t : Nat) (d : Cell), w.turns.length = 12 →
        (∃ a, w.turns = old.word.turns ++ [a]) →
        AtlasCohort.primitive w.turns = true → d ≠ (0,0) →
        Translation.Events w d 46 t →
        (P (fun i => (orbit w (t+i)).observe) ↔ passes w t) := by
  rintro ⟨P,invariant,correct⟩
  have a := correct left.word 122482 (1,1) rfl ⟨.left,words.1⟩ LLRRLRLRRLLL.proved.primitive
    (by decide) (fun k hk => LLRRLRLRRLLL.proved.events k (show 122448 ≤ k by omega))
  have b := correct right.word 54894 (-1,-1) rfl ⟨.right,words.2.1⟩
    Short30.LLRRLRLRRLLR.proved.primitive (by decide)
    (fun k hk => Short30.LLRRLRLRRLLR.proved.events k (show 54889 ≤ k by omega))
  obtain ⟨yes,no⟩ := (disagreement 5).mpr (by decide)
  apply no
  apply b.mp
  have same : (fun i => (orbit right.word (54894+i)).observe) =
      fun i => half (4,18) (orbit left.word (122482+i)).observe := by
    funext i
    simpa only [← Nat.add_assoc] using aligned (5+i)
  rw [same]
  exact (invariant (fun i => (orbit left.word (122482+i)).observe)).mpr (a.mpr yes)

end AtlasFrontier.Short16.Period46
