import FinalR.Boundary

/-! The converse to lag reduction fails, even on a primitive blank
walk. The single-lag acceptance set need not be an upper interval. -/
namespace AtlasFrontier.FinalR.LLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

theorem clock : Translation.Join band.word (-1,-1) 18 38 := by
  refine ⟨by decide,by decide,fun h => classified.allowed h,?_,?_,?_,
    readings_of_entrance evidence.continuation entry⟩
  · change (track 55).cell ≠ shift (-1,-1) 1 (track 37).cell
    rw [(Comparison.state_at seg55).1,(Comparison.state_at seg37).1]
    decide +kernel
  · change (track 56).cell = shift (-1,-1) 1 (track 38).cell
    rw [(Comparison.state_at seg56).1,(Comparison.state_at seg38).1]
    decide +kernel
  · intro eq
    have h := congrArg PowerTransfer.side eq
    change PowerTransfer.side (track 56).heading = PowerTransfer.side (track 38).heading at h
    rw [(Comparison.state_at seg56).2.1,(Comparison.state_at seg38).2.1] at h
    exact (by decide : at56.heading ≠ at38.heading) h

abbrev early (z : Cell) : Prop := z.1 ≤ 2 ∧ z.2 ≤ -1 ∧ (0 ≤ z.1 ∨ z.2 ≤ -2)
abbrev late (z : Cell) : Prop := z.1 ≤ 2 ∧ z.2 ≤ -2
abbrev narrow : Panel := ⟨0,-4,3,4⟩
abbrev wide : Panel := ⟨-2,-4,5,3⟩

/-- Remove the half-row containing the pre-existing mark at (−1,−1).
The remaining region is forward invariant but is not closed under boxes. -/
theorem first_region : Rectangle.Region band.word 39 (-1,-1) narrow early := by
  refine ⟨?_,?_,?_,clear_of_snapshot (r := window) (bits := 4) (b := band)
    (R := early) (W := narrow) seg39 (by decide +kernel)⟩
  · intro z h; simp [Panel.Inside,early] at *; omega
  · intro z h n; simp [shift,early] at *; omega
  · intro z h g; simp [Panel.Inside,shift,early] at *; omega

theorem last_region : Rectangle.Region band.word 56 (-1,-1) wide late := by
  refine ⟨?_,?_,?_,clear_of_snapshot (r := window) (bits := 4) (b := band)
    (R := late) (W := wide) seg56 (by decide +kernel)⟩
  · intro z h; simp [Panel.Inside,late] at *; omega
  · intro z h n; simp [shift,late] at *; omega
  · intro z h g; simp [Panel.Inside,shift,late] at *; omega

theorem early_cover (i : Nat) (h : i < 30) : narrow.Inside (track (39+i)).cell := by
  have ok : ((List.range 30).all fun j =>
    match grid.run (ant band) j at39 with
    | none => false
    | some s => decide (narrow.Inside s.cell)) = true := by decide +kernel
  have mem := List.all_eq_true.mp ok i (List.mem_range.mpr h)
  cases run : grid.run (ant band) i at39 <;> simp [run] at mem
  rw [(Comparison.state_at (seg39.append (Frame.run_sound run))).1]
  exact mem

theorem early_success {T : Nat} (lo : 39 ≤ T) (hi : T ≤ 51) :
    Rectangle band.word T 18 (-1,-1) narrow := by
  apply first_box.of_region_cover first_region lo (m := 1) (by decide) first_region.sub
  intro j hj
  rw [show T+j = 39+(T+j-39) by omega]
  exact early_cover _ (by omega)

theorem mark :
    (track 39).symbols (-1,-1) = 2 ∧ (track 57).symbols (-2,-2) = 0 ∧
    (track 55).cell = (2,-1) ∧ (track 69).cell = (-1,-2) := by
  rw [(Comparison.state_at seg39).2.2,(Comparison.state_at seg57).2.2,
      (Comparison.state_at seg55).1,(Comparison.state_at seg69).1]
  decide +kernel

/-- All periods long enough to include both 55 and 69 fail through 55. -/
theorem blocked {T q : Nat} {v : Cell} {U : Panel}
    (lo : 39 ≤ T) (hi : T ≤ 55) (reaches : 69 < T+q)
    (r : Rectangle band.word T q v U) : False := by
  obtain ⟨a,b,x,y⟩ := mark
  have inside := r.forced_corner (z := (-1,-1)) (a := 69) (b := 55)
    (by omega) reaches hi (by omega) (by rw [y]) (by rw [x])
  apply Rectangle.conflict_at_multiple (z := (-1,-1)) (B := 39) clock.events
    Full.certificate _ (by decide) lo (by omega) (by omega) r inside
  change (track 57).symbols (-2,-2) ≠ (track 39).symbols (-1,-1)
  rw [a,b]
  decide

/-- Exact classification of all starts, signed drifts and lags, including zero. -/
theorem rectangles (T q : Nat) (v : Cell) :
    (∃ U, Rectangle band.word T q v U) ↔
    Allowed 18 (-1,-1) q v ∧ (56 ≤ T ∨ (q = 18 ∧ 39 ≤ T ∧ T ≤ 51)) := by
  constructor
  · rintro ⟨U,r⟩
    obtain ⟨lo,ok⟩ := (clock.event_lags r.positive).mp r.readings
    refine ⟨ok,?_⟩
    by_cases later : 56 ≤ T
    · exact Or.inl later
    have bound : T+q ≤ 69 := by
      by_cases hit : 69 < T+q
      · exact False.elim (blocked lo (by omega) hit r)
      omega
    obtain ⟨m,hm,hq,_⟩ := ok
    omega
  · rintro ⟨⟨m,hm,rfl,rfl⟩,h⟩
    rcases h with lateStart | ⟨unit,lo,hi⟩
    · obtain ⟨U,u⟩ := Rectangle.hull_exists band.word T (Nat.mul_pos clock.positive hm)
      refine ⟨U,Full.certificate.region_hull last_region ?_ lateStart hm u⟩
      intro a b c e z ha hb hc he h
      unfold Rectangle.Between at h
      unfold late at *
      omega
    · rw [show m=1 by omega]
      exact ⟨_,early_success lo hi⟩

/-- One copy passes at 39, but neither doubling the lag nor delaying
the same test to 52 preserves that success. -/
theorem counterexamples :
    (∃ U, Rectangle band.word 39 18 (-1,-1) U) ∧
    (¬ ∃ U, Rectangle band.word 39 36 (-2,-2) U) ∧
    (¬ ∃ U, Rectangle band.word 52 18 (-1,-1) U) ∧
    (∃ U, Rectangle band.word 56 36 (-2,-2) U) := by
  refine ⟨⟨_,first_box⟩,?_,?_,(rectangles _ _ _).mpr
    ⟨⟨2,by decide,rfl,rfl⟩,Or.inl (by decide)⟩⟩
  · rintro ⟨U,r⟩
    exact blocked (by decide) (by decide) (by decide) r
  · rintro ⟨U,r⟩
    exact blocked (by decide) (by decide) (by decide) r

end AtlasFrontier.FinalR.LLR
