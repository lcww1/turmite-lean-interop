import Return92.Layout

/-! A single test of a terminal snapshot suffices for both hypotheses of
the unequal-drift solver. This does not assert that the snapshot is reached. -/
namespace AtlasFrontier.LastFailure.Return92
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

private theorem high {s : Snapshot} (pass : ∀ t ∈ tests, t.pass s = true)
    (z : Cell) (l : -316 ≤ z.1) (r : z.1 ≤ -286) (b : limit z.1 < z.2) (a : z.2 ≤ 173) :
    read frame s.board z = (band.expand start).symbols z := by
  have ok := upper_layout
  simp only [upper,List.all_eq_true,List.mem_range,covered,Bool.and_eq_true,
    decide_eq_true_eq,List.any_eq_true] at ok
  have part : ∀ u ∈ (strip z.1).cells, frame.Inside u ∧
      ∃ t ∈ tests, t.covers frame u ((band.expand start).symbols u) = true := by
    have h := ok (z.1+316).toNat (by omega)
    rwa [show ((z.1+316).toNat : Int)-316 = z.1 by omega] at h
  have inside : (strip z.1).Inside z := by
    simp only [strip,Panel.Inside]
    omega
  obtain ⟨mem,t,here,test⟩ := part z ((strip z.1).covers inside)
  exact GainOnly.Test.sound mem test (pass _ here)

private theorem far {s : Snapshot} (pass : ∀ t ∈ tests, t.pass s = true)
    (z : Cell) (mem : z ∈ marks) : axis.idle z ∧ read frame s.board z ≠ 0 := by
  have check := remote_layout
  simp only [remote,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at check
  obtain ⟨⟨idle,inFrame⟩,t,h,nonzero,covers⟩ := check _ mem
  exact ⟨idle,by rw [GainOnly.Test.sound inFrame covers (pass _ h)]; exact nonzero⟩

private theorem outside {z : Cell} (off : ¬ broad.Inside z) :
    (band.expand start).symbols z = 0 := by
  have no : ¬ band.frame.Inside z := off
  simp only [Zone.expand,Zone.raw,ite_eq_right no,Nat.zero_mod]

/-- In the quadrant a nonzero cell above the cut is active and in the
local window. A nonzero cell below or on it has a dominating witness. -/
private theorem dichotomy {s : Snapshot} (pass : ∀ t ∈ tests, t.pass s = true)
    {z : Cell} (q : axis.Q z) (ink : read frame s.board z ≠ 0) :
    (broad.Inside z ∧ ¬ axis.idle z) ∨
    (axis.idle z ∧ ∃ a ∈ marks, axis.X a ≤ axis.X z ∧ axis.Y z ≤ axis.Y a) := by
  have box : frame.Inside z := Classical.byContradiction fun no => ink (ite_eq_right no)
  change -346 ≤ -z.2*2 ∧ 288 ≤ -z.1*1 at q
  simp only [frame,TurmiteInterop.Replay.Frame.Inside] at box
  obtain ⟨cap,m,mem,hx,hy⟩ := frontier z.1 (by omega) (by omega)
  by_cases up : limit z.1 < z.2
  · left
    rw [high pass _ (by omega) (by omega) up (by omega)] at ink
    have inside : broad.Inside z := Classical.byContradiction fun no => ink (outside no)
    refine ⟨inside,?_⟩
    intro idle
    have empty : (broad.cells.all fun a => decide
        (¬ axis.Q a ∨ ¬ axis.idle a ∨ (band.expand start).symbols a = 0)) = true := by
      decide +kernel
    exact ink (((of_decide_eq_true (List.all_eq_true.mp empty _ (broad.covers inside))).resolve_left
      (fun nope => nope q)).resolve_left (fun nope => nope idle))
  right
  refine ⟨?_,m,mem,?_⟩
  · change -608 < -z.2*2 - -z.1*1
    omega
  change -m.2*2 ≤ -z.2*2 ∧ -z.1*1 ≤ -m.1*1
  omega

/-- This applies to any sparse tape satisfying the masks. No specific
values are required elsewhere, even on the rest of the staircase. -/
theorem masked {s : Snapshot}
    (endpt : TurmiteInterop.walk (ant band) TurmiteInterop.blank 32941419 = decode frame s)
    (ok : GainOnly.accepts start tests s = true) : Arrival 32941419 ∧ Extra := by
  rw [show TurmiteInterop.walk (ant band) TurmiteInterop.blank 32941419 =
      PowerTransfer.state (orbit band.word 32941419) by
        rw [← Memory.walk_blank]
        exact PowerTransfer.walk_eq band.word TurmiteLean.Highways.blank 32941419] at endpt
  simp only [GainOnly.accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have field : (orbit band.word 32941419).symbols = read frame s.board :=
    congrArg TurmiteInterop.State.symbols endpt
  constructor
  · rw [arrival_iff]
    refine ⟨by rw [shift_zero]; exact (congrArg TurmiteInterop.State.cell endpt).trans ok.1.1,?_,?_⟩
    · have eq := (congrArg TurmiteInterop.State.heading endpt).trans ok.1.2
      change PowerTransfer.side _ = PowerTransfer.side _ at eq
      change _ = start.face
      cases h : (orbit band.word 32941419).heading <;>
        cases h' : start.face <;> first | rfl | (rw [h,h'] at eq; contradiction)
    intro z hz
    rw [shift_zero,field]
    obtain ⟨v,j,inside,rfl⟩ := hz
    by_cases west : -316 ≤ (shift band.drift j v).1
    · apply high ok.2 _ west
      · simp only [shift,band,broad,Panel.Inside] at *
        omega
      · by_cases near : -287 ≤ (shift band.drift j v).1
        · rw [limit,ite_eq_left near]
          simp only [shift,band,broad,Panel.Inside] at *
          omega
        have bound := (frontier _ west (by omega)).1
        simp only [shift,band,broad,Panel.Inside] at *
        omega
      · simp only [shift,band,broad,Panel.Inside] at *
        omega
    have gone : ¬ frame.Inside (shift band.drift j v) := fun h => west h.1
    have off : ¬ broad.Inside (shift band.drift j v) := by
      simp only [broad,Panel.Inside]
      omega
    rw [outside off]
    exact ite_eq_right gone
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z mem
    rw [field]
    exact far ok.2 _ mem
  · intro z q idle nz
    rw [field] at nz
    exact ((dichotomy ok.2 q nz).resolve_left (fun h => h.2 idle)).2
  intro z q active miss
  rw [field]
  apply Classical.byContradiction
  intro nz
  have inside := ((dichotomy ok.2 q nz).resolve_right (fun h => active h.1)).1
  exact miss ⟨z,0,inside,by simp⟩

end AtlasFrontier.LastFailure.Return92
