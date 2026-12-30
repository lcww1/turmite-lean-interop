import GainTwentyFour.Sample

/-! The sampled condition at t is equivalent to the entire forward-sweep
entrance at t+62, once the approach pose and clear region are known.
Under these hypotheses arrival already forces the extra phase test. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open Probe LastFailure.LLRRLLR GainSixteen
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
private theorem join (s : State) (n m : Nat) : walk w (walk w s n) m = walk w s (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (step w) ih

attribute [local irreducible] TurmiteLean.Highways.orbit walk

/-- The actual pose and agreement on the entire infinite forward sweep. -/
def Target (s : State) :=
  pose s = ⟨start.cell,PowerTransfer.side start.face⟩ ∧
  ∀ z, band.Scope z → s.symbols z = (band.expand start).symbols z

theorem target_orbit (t : Nat) : Target (Ray.state t) ↔ Arrival t := by
  rw [Ray.state_orbit]
  unfold Target Arrival Zone.Entry
  constructor
  · rintro ⟨h,agree⟩
    refine ⟨by rw [shift_zero]; exact congrArg Pose.cell h,?_,fun z hz => ?_⟩
    · have eq : PowerTransfer.side (TurmiteLean.Highways.orbit band.word t).heading =
          PowerTransfer.side start.face := congrArg Pose.face h
      change (TurmiteLean.Highways.orbit band.word t).heading = start.face
      cases a : (TurmiteLean.Highways.orbit band.word t).heading <;>
        first | rfl | (rw [a] at eq; contradiction)
    rw [shift_zero]
    exact agree z hz
  intro h
  refine ⟨?_,fun z hz => ?_⟩
  · simp only [pose,PowerTransfer.state,h.cell,h.heading,shift_zero,Zone.expand]
  have v := h.field z hz
  rw [shift_zero] at v
  exact v

private theorem interior (z : Cell) (mem : z ∈ broad.cells) :
    band.Scope z ∧ (band.expand start).symbols z =
      (SparseReplay.decode Ray.frame GainOnly.atClock).symbols z := by
  have ok : (broad.cells.all fun u => decide
      (band.flag u ∧ (band.expand start).symbols u =
        (SparseReplay.decode Ray.frame GainOnly.atClock).symbols u)) = true := by decide +kernel
  obtain ⟨active,val⟩ := of_decide_eq_true (List.all_eq_true.mp ok z mem)
  exact ⟨band.use active,val⟩

private theorem exterior (z : Cell) (swept : band.Scope z) (off : z ∉ broad.cells) :
    allow z = false ∧ z ∉ sites top descent ∧ (band.expand start).symbols z = 0 := by
  have away : ¬broad.Inside z := fun h => off (broad.covers h)
  obtain ⟨u,k,flag,eq⟩ := swept
  have inside := (exact_mask _).mp flag
  have excluded : z.1 ≤ -169 ∧ 90 ≤ z.2 ∧ z ≠ (-169,100) ∧ ¬region z := by
    simp only [TurmiteLean.Highways.Frontier.shift,ne_eq,Prod.ext_iff,band,broad,Panel.Inside,region]
      at eq inside away ⊢
    omega
  refine ⟨by simp [allow,excluded.2.2.2]; omega,?_,?_⟩
  · have ok : ((sites top descent).all fun v =>
        decide (broad.Inside v ∨ v.1 = -168 ∨ v = (-169,100))) = true := by decide +kernel
    intro hit
    rcases of_decide_eq_true (List.all_eq_true.mp ok z hit) with h|h|h
    · exact away h
    · omega
    · exact excluded.2.2.1 h
  · have outside : ¬band.frame.Inside z := away
    simp [Zone.expand,Zone.raw,outside]

variable {s : State}

private theorem prior (valid : Valid w s) (hit : Target (walk w s 62)) :
    Matched (walk w s 12) := by
  apply GainSixteen.Reverse.pullback (w := w) (n := 50)
    (fun j hj => Ray.reference.covered j (by omega)) Ray.in_range
    (fun z _ => valid_walk valid 12 _)
  rw [Ray.interior,join]
  refine ⟨?_,?_,?_⟩
  · exact (congrArg Pose.cell hit.1).trans (by decide +kernel)
  · exact (congrArg Pose.face hit.1).trans (by decide +kernel)
  intro z mem
  rw [show TurmiteInterop.shift (0,0) z = z by simp [TurmiteInterop.shift]]
  exact (hit.2 z (interior z mem).1).trans (interior z mem).2

/-- After the twelve moves, every remaining departure of this
fifty-move segment is inside the panel. -/
private theorem final_state (matched : Matched (walk w s 12)) :
    walk w s 62 = LocalReplay.splice broad.cells (0,0)
      (SparseReplay.decode Ray.frame GainOnly.atClock) (walk w s 12) := by
  have h := Ray.reference.prefix matched (by decide : 50 ≤ 254)
  rw [Ray.interior,join] at h
  exact h

theorem target_iff (h : Early s) (valid : Valid w s) :
    Target (walk w s 62) ↔ Digits s ∧ Right s := by
  refine ⟨fun hit => (match_iff h valid).mp (prior valid hit),?_⟩
  intro yes
  have matched := (match_iff h valid).mpr yes
  have update := (snapshot h ((right_test h valid).mpr yes.2)).2
  rw [final_state matched]
  refine ⟨?_,?_⟩
  · change (⟨TurmiteInterop.shift (0,0) GainOnly.atClock.cell,GainOnly.atClock.heading⟩ : Pose) = _
    decide +kernel
  intro z hz
  by_cases mem : z ∈ broad.cells
  · have eq := LocalReplay.splice_inside (v := (0,0))
      (SparseReplay.decode Ray.frame GainOnly.atClock) (walk w s 12) mem
    rw [show TurmiteInterop.shift (0,0) z = z by simp [TurmiteInterop.shift]] at eq
    exact eq.trans (interior z mem).2.symm
  have off : LocalReplay.unshift (0,0) z ∉ broad.cells := by simpa [LocalReplay.unshift] using mem
  obtain ⟨outside,miss,zero⟩ := exterior z hz mem
  rw [LocalReplay.splice_outside _ _ off,update,ite_eq_right miss,h.clear _ outside,zero]

/-- The departure from (−168,94) is the last of the twelve moves.
It takes a right turn, so the extra test follows from the entrance. -/
theorem post_phase (h : Early s) (valid : Valid w s) (hit : Target (walk w s 62)) :
    rightPhase ((walk w s 62).symbols extra) := by
  have matched := prior valid hit
  have turns := (match_iff h valid).mp matched
  have update := (snapshot h ((right_test h valid).mpr turns.2)).2
  rw [final_state matched,LocalReplay.splice_outside _ _ (by decide +kernel),update,
    ite_eq_left (by decide +kernel : extra ∈ sites top descent)]
  rcases turns.2 extra (by decide +kernel) with a|a|a <;> rw [a] <;> unfold rightPhase <;> decide +kernel

theorem arrival_iff {t : Nat} (h : Early (Ray.state t)) :
    Arrival (t+62) ↔ Digits (Ray.state t) ∧ Right (Ray.state t) := by
  rw [←target_orbit,Ray.join]
  exact target_iff h (valid_walk (valid_blank _) _)

theorem four_clocks {t : Nat} (h : Early (Ray.state t)) (hit : Arrival (t+62)) :
    Short62.Proved (claimAt (t+10)) := by
  apply (proved_iff (i := t+10) hit).mpr
  have target := (target_orbit _).mpr hit
  rw [Ray.join] at target
  have check := post_phase h (valid_walk (valid_blank _) _) target
  rw [←Ray.join,Ray.state_orbit] at check
  exact check

end AtlasFrontier.GainTwentyFour.Columns
