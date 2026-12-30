import FinalR.Clock
import FinalR.Short
import FinalR.Long
import Corner

namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Reduce an arbitrary proposed lag before testing the obstruction.
In particular the failure proof need not assume a later good rectangle. -/
theorem Translation.Join.rectangles {w : Word} {A p E : Nat} {d : Cell}
    {W : Panel} {R : Cell → Prop} (c : Translation.Join w d p A)
    (fail : ∀ {T U}, A+1 ≤ T → Rectangle w T p d U → E ≤ T)
    (good : Rectangle w E p d W) (reg : Rectangle.Region w E d W R)
    (closed : Rectangle.BoxClosed R) (T q : Nat) (v : Cell) :
    (∃ U, Rectangle w T q v U) ↔ E ≤ T ∧ Allowed p d q v := by
  constructor
  · rintro ⟨U,r⟩
    obtain ⟨lo,ok⟩ := (c.event_lags r.positive).mp r.readings
    refine ⟨?_,ok⟩
    obtain ⟨m,hm,rfl,rfl⟩ := ok
    obtain ⟨B,u⟩ := Rectangle.hull_exists w T c.positive
    exact fail lo (r.reduce_lag ((c.events_iff T).mpr lo) c.positive c.moves hm u)
  · rintro ⟨lo,m,hm,rfl,rfl⟩
    obtain ⟨U,h⟩ := Rectangle.hull_exists w T (Nat.mul_pos c.positive hm)
    exact ⟨U,good.region_hull reg closed lo hm h⟩

namespace FinalR
theorem clear_of_snapshot {r : Window} {bits : Nat} {b : Zone} {T : Nat} {W : Panel}
    {s : TurmiteInterop.Replay.Snapshot} {R : Cell → Prop} [DecidablePred R]
    (seg : (r.frame bits).Segment (ant b) TurmiteInterop.Replay.initial s T)
    (ok : (r.box.cells.all fun z => decide (R z → ¬ W.Inside z →
       (r.frame bits).read s.board z = 0)) = true) :
    ∀ z, R z → ¬ W.Inside z → (orbit b.word T).symbols z = 0 := by
  intro z hz off
  rw [(Comparison.state_at seg).2.2]
  by_cases mem : r.box.Inside z
  · exact (of_decide_eq_true (List.all_eq_true.mp ok z (r.box.covers mem))) hz off
  · exact ite_eq_right mem

namespace Short

theorem clock : Translation.Join band.word (7,-7) 326 333 := by
  refine ⟨by decide,by decide,fun h => classified.allowed h,?_,?_,?_,
    readings_of_entrance evidence.continuation entry⟩
  · change (track 658).cell ≠ shift (7,-7) 1 (track 332).cell
    rw [(Comparison.state_at seg658).1,(Comparison.state_at seg332).1]
    decide +kernel
  · change (track 659).cell = shift (7,-7) 1 (track 333).cell
    rw [(Comparison.state_at seg659).1,(Comparison.state_at seg333).1]
    decide +kernel
  · intro eq
    have h := congrArg PowerTransfer.side eq
    change PowerTransfer.side (track 659).heading = PowerTransfer.side (track 333).heading at h
    rw [(Comparison.state_at seg659).2.1,(Comparison.state_at seg333).2.1] at h
    exact (by decide : at659.heading ≠ at333.heading) h
theorem conflicts :
    (band.frame.cells.filter fun z => decide
      ((track 334).symbols z ≠ (track 660).symbols (shift (7,-7) 1 z))) =
      [(1,-2),(1,-1)] := by
  rw [(Comparison.state_at seg334).2.2,(Comparison.state_at seg660).2.2]
  decide +kernel

theorem skipped :
    ¬ band.flag (1,-2) ∧ (track 334).symbols (1,-2) = 8 ∧
    (track 660).symbols (8,-9) = 7 ∧ (track 354).cell = (1,-5) ∧
    (track 452).cell = (4,-2) := by
  rw [(Comparison.state_at seg334).2.2,(Comparison.state_at seg660).2.2,
      (Comparison.state_at seg354).1,(Comparison.state_at seg452).1]
  decide +kernel

/-- The column is forced through start 354, and every such block
still crosses row −2. The next period need not be examined. -/
theorem obstruction {T : Nat} {U : Panel} (lo : 334 ≤ T)
    (r : Rectangle band.word T 326 (7,-7) U) : 355 ≤ T := by
  by_cases early : T < 355
  · obtain ⟨_,a,b,x,y⟩ := skipped
    have bad : (track 660).symbols (shift (7,-7) 1 (1,-2)) ≠ (track 334).symbols (1,-2) := by
      change (track 660).symbols (8,-9) ≠ _
      rw [a,b]
      decide
    have inside := r.forced_corner (z := (1,-2)) (a := 354) (b := 452)
      (by omega) (by omega) (by omega) (by omega) (by rw [x]) (by rw [y])
    exact False.elim (r.excludes_conflict clock.events bad lo _ 0 (by simp) inside)
  omega

abbrev sector (z : Cell) : Prop := 2 ≤ z.1 ∧ z.2 ≤ -2
abbrev tight : Panel := ⟨2,-12,12,11⟩

theorem region : Rectangle.Region band.word 355 (7,-7) tight sector := by
  refine ⟨?_,?_,?_,clear_of_snapshot (r := window) (bits := 4) (b := band)
    (R := sector) (W := tight) seg355 (by decide +kernel)⟩
  · intro z h; simp [Panel.Inside,sector] at *; omega
  · intro z h n; simp [shift,sector] at *; omega
  · intro z h g; simp [Panel.Inside,shift,sector] at *; omega

theorem rectangles (T q : Nat) (v : Cell) :
    (∃ U, Rectangle band.word T q v U) ↔ 355 ≤ T ∧ Allowed 326 (7,-7) q v :=
  clock.rectangles obstruction Full.certificate region
    (by intro a b c e z ha hb hc he h; unfold Rectangle.Between at h; unfold sector at *; omega)
    T q v

end Short

namespace Long

theorem clock : Translation.Join band.word (-7,-7) 386 274 := by
  refine ⟨by decide,by decide,fun h => classified.allowed h,?_,?_,?_,
    readings_of_entrance evidence.continuation entry⟩
  · change (track 659).cell ≠ shift (-7,-7) 1 (track 273).cell
    rw [(Comparison.state_at seg659).1,(Comparison.state_at seg273).1]
    decide +kernel
  · change (track 660).cell = shift (-7,-7) 1 (track 274).cell
    rw [(Comparison.state_at seg660).1,(Comparison.state_at seg274).1]
    decide +kernel
  · intro eq
    have h := congrArg PowerTransfer.side eq
    change PowerTransfer.side (track 660).heading = PowerTransfer.side (track 274).heading at h
    rw [(Comparison.state_at seg660).2.1,(Comparison.state_at seg274).2.1] at h
    exact (by decide : at660.heading ≠ at274.heading) h

abbrev sector (z : Cell) : Prop := z.1 ≤ -2 ∧ z.2 ≤ -1
abbrev tight : Panel := ⟨-11,-11,10,11⟩

theorem region : Rectangle.Region band.word 275 (-7,-7) tight sector := by
  refine ⟨?_,?_,?_,clear_of_snapshot (r := window) (bits := 4) (b := band)
    (R := sector) (W := tight) seg275 (by decide +kernel)⟩
  · intro z h; simp [Panel.Inside,sector] at *; omega
  · intro z h n; simp [shift,sector] at *; omega
  · intro z h g; simp [Panel.Inside,shift,sector] at *; omega

theorem rectangles (T q : Nat) (v : Cell) :
    (∃ U, Rectangle band.word T q v U) ↔ 275 ≤ T ∧ Allowed 386 (-7,-7) q v :=
  clock.rectangles (fun h _ => h) Full.certificate region
    (by intro a b c e z ha hb hc he h; unfold Rectangle.Between at h; unfold sector at *; omega)
    T q v

end Long

end FinalR
end AtlasFrontier
