module

public import Thirteen.Case
public import Eleven.Mirror

@[expose] public section


/-! Recover the exit time, area and dimensions of the earlier 4,096-square
census for the reflected word. The proof counts distinct departures, including
any cells whose phase has cycled to zero. See THIRTEEN.md. -/
namespace AtlasFrontier.Verified.LLLLLLRRRRLRL.Exit
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

private def listCells : Nat → Snapshot → List Cell
  | 0, _ => []
  | n+1, s => s.cell :: listCells n ((grid.advance (ant band) s).getD initial)

private theorem listCells_iff {T n : Nat} {s u : Snapshot}
    (start : grid.Segment (ant band) initial s T)
    (ok : grid.run (ant band) n s = some u) (z : Cell) :
    z ∈ listCells n s ↔ ∃ j < n, (track (T+j)).cell = z := by
  induction n generalizing T s with
  | zero => simp [listCells]
  | succ n ih =>
    cases h : grid.advance (ant band) s with
    | none => simp [Frame.run,h] at ok
    | some a =>
      have step : grid.run (ant band) 1 s = some a := by simp [Frame.run,h]
      have more : grid.run (ant band) n a = some u := by simpa [Frame.run,h] using ok
      rw [listCells,h,Option.getD_some,List.mem_cons,ih (start.append (Frame.run_sound step)) more]
      constructor
      · rintro (rfl | ⟨j,hj,rfl⟩)
        · exact ⟨0,by omega,(Comparison.state_at start).1⟩
        · exact ⟨j+1,by omega,by rw [show T+(j+1)=T+1+j by omega]⟩
      · rintro ⟨j,hj,rfl⟩
        cases j with
        | zero => exact Or.inl (Comparison.state_at start).1
        | succ j => exact Or.inr ⟨j,by omega,by rw [show T+1+j=T+(j+1) by omega]⟩

private def at345 : Snapshot := ⟨(5,2),.east,0x6622000000073b42000000527b42000004077b4200002a477b2000024a12b200000225522⟩
private def at525 : Snapshot := ⟨(7,4),.east,0x6622000000073b42000000527b42000004077b4200002a477b4200024a477b4200024a477b2000024a12b200000225522⟩

private def base : List Cell :=
  [(-2,-2),(-2,-1),(-2,0),(-2,1),
   (-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),
   (0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),
   (1,-2),(1,-1),(1,0),(1,1),(1,2),(1,3),(1,4),
   (2,-2),(2,-1),(2,0),(2,1),(2,2),(2,3),(2,4),
   (3,-2),(3,-1),(3,0),(3,1),(3,2),(3,3),(3,4),
   (4,-1),(4,0),(4,1),(4,2),(4,3),(4,4)]

private def fresh : List Cell :=
  [(2,5),
   (3,5),(3,6),
   (4,5),(4,6),
   (5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),
   (6,1),(6,2),(6,3),(6,4),(6,5),(6,6)]

private def reused : List Cell :=
  [(2,4),
   (3,1),(3,2),(3,3),(3,4),
   (4,0),(4,1),(4,2),(4,3),(4,4)]

private theorem seg345 : grid.Segment (ant band) initial at345 345 :=
  seg291.append (Frame.certify (n := 54) (by decide +kernel))

private theorem whole {X Y : List Cell}
    (h : X.all (fun z => Y.contains z) && Y.all (fun z => X.contains z)) (z : Cell) :
    z ∈ X ↔ z ∈ Y := by
  rw [Bool.and_eq_true] at h
  exact ⟨fun m => List.contains_iff_mem.mp (List.all_eq_true.mp h.1 z m),
         fun m => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 z m)⟩

private theorem base_iff (z : Cell) : z ∈ base ↔ ∃ t < 345, (track t).cell = z := by
  have initialSeg : grid.Segment (ant band) initial initial 0 := Frame.run_sound rfl
  have eq := whole (X := base) (Y := (listCells 345 initial).eraseDups) (by decide +kernel) z
  rw [List.mem_eraseDups,listCells_iff (u := at345) initialSeg (by decide +kernel)] at eq
  simpa using eq

private theorem block_iff (z : Cell) :
    z ∈ fresh ++ reused ↔ ∃ j < 180, (track (345+j)).cell = z := by
  have eq := whole (X := fresh ++ reused) (Y := (listCells 180 at345).eraseDups) (by decide +kernel) z
  rw [List.mem_eraseDups,listCells_iff (u := at525) seg345 (by decide +kernel)] at eq
  exact eq

/-- Each new block contributes 18 cells in the next two rows or columns.
The ten other cells in the block have already been seen. -/
private def footprint : Nat → List Cell
  | 0 => base
  | n+1 => footprint n ++ fresh.map (shift (2,2) n)

private theorem size (n : Nat) : (footprint n).length = 42 + 18*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [footprint,List.length_append,List.length_map,ih,show fresh.length = 18 from rfl]
    omega

private theorem outside {z : Cell} (hz : z ∈ fresh) :
    5 ≤ z.1 ∨ 5 ≤ z.2 := by
  have h : (fresh.all fun c => decide (5 ≤ c.1 ∨ 5 ≤ c.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hz)

private theorem bounds (n : Nat) (z : Cell) (hz : z ∈ footprint n) :
    -2 ≤ z.1 ∧ z.1 ≤ 4 + 2*(n:Int) ∧ -2 ≤ z.2 ∧ z.2 ≤ 4 + 2*(n:Int) := by
  induction n generalizing z with
  | zero =>
    have h : (base.all fun c => decide
        (-2 ≤ c.1 ∧ c.1 ≤ 4 ∧ -2 ≤ c.2 ∧ c.2 ≤ 4)) = true := by decide +kernel
    simpa using of_decide_eq_true (List.all_eq_true.mp h _ hz)
  | succ n ih =>
    rw [footprint,List.mem_append,List.mem_map] at hz
    rcases hz with prev | ⟨x,hx,rfl⟩
    · have := ih z prev
      omega
    have h : (fresh.all fun c => decide
        (-2 ≤ c.1 ∧ c.1 ≤ 6 ∧ -2 ≤ c.2 ∧ c.2 ≤ 6)) = true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp h _ hx)
    simp [shift]
    omega

private theorem distinct (n : Nat) : (footprint n).Nodup := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [footprint,List.nodup_append]
    refine ⟨ih,List.Pairwise.map _ ?_ (show fresh.Nodup by decide +kernel),?_⟩
    · intro a b ne eq
      exact ne (by simpa [shift,Prod.ext_iff] using eq)
    · intro a ha b hb eq
      subst b
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      have upper := bounds n _ ha
      have lower := outside hx
      simp [shift] at upper
      omega

private theorem old (n : Nat) (z : Cell) (hz : z ∈ reused) :
    shift (2,2) n z ∈ footprint n := by
  induction n generalizing z with
  | zero =>
    have h : (reused.all fun c => base.contains c) = true := by decide +kernel
    rw [footprint,shift_zero]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ hz)
  | succ n ih =>
    have h : (reused.all fun c => (fresh ++ reused).contains (shift (2,2) 1 c)) = true :=
      by decide +kernel
    have elem := List.contains_iff_mem.mp (List.all_eq_true.mp h _ hz)
    rw [footprint,List.mem_append,List.mem_map,show shift (2,2) (n+1) z =
        shift (2,2) n (shift (2,2) 1 z) by simp [shift]; omega]
    rcases List.mem_append.mp elem with f | r
    · exact Or.inr ⟨_,f,rfl⟩
    exact Or.inl (ih _ r)

private theorem translated (n j : Nat) :
    (track (345 + 180*n + j)).cell = shift (2,2) n (track (345+j)).cell := by
  rw [Nat.add_right_comm]
  exact iterated_drift (f := fun i => (track i).cell)
    ((positions_iff 210).mpr (by decide)) (345+j) (by omega) n

private theorem exact_footprint (n : Nat) (z : Cell) :
    z ∈ footprint n ↔ ∃ t < 345 + 180*n, (track t).cell = z := by
  induction n with
  | zero => exact base_iff z
  | succ n ih =>
    rw [footprint,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨t,ht,rfl⟩ | ⟨x,hx,rfl⟩)
      · exact ⟨t,by omega,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (block_iff x).mp (List.mem_append.mpr (Or.inl hx))
      exact ⟨345+180*n+j,by omega,translated n j⟩
    · rintro ⟨t,ht,e⟩
      by_cases earlier : t < 345+180*n
      · exact Or.inl ⟨t,earlier,e⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt earlier)
      rw [translated] at e
      rcases List.mem_append.mp ((block_iff _).mpr ⟨j,by omega,rfl⟩) with f | r
      · exact Or.inr ⟨_,f,e⟩
      exact Or.inl (ih.mp (e ▸ old n _ r))

private theorem extremes (n : Nat) :
    (-2,-2) ∈ footprint n ∧ (4 + 2*(n:Int),4 + 2*(n:Int)) ∈ footprint n := by
  induction n with
  | zero => decide +kernel
  | succ k ih =>
    rw [footprint,List.mem_append,List.mem_append]
    exact ⟨Or.inl ih.1, Or.inr (List.mem_map.mpr ⟨(6,6),by decide +kernel,by simp [shift]; omega⟩)⟩

/-- The literal mirror spelling in the archived morphology census. -/
def reported : Word :=
  ⟨[.right,.right,.right,.right,.right,.right,.left,.left,.left,.left,.right,.left,.right],
   by decide⟩

/-- The reflected word also has a 40-cell certificate at 291, in Lean's
north-positive coordinates. -/
theorem mirrored : Rectangle reported 291 180 (-2,2) ⟨-6,-1,5,8⟩ :=
  Mirror.rectangle At291.certificate

/-- Coordinates relative to the centre, with y increasing southward. -/
def scan (t : Nat) : Cell :=
  let z := (orbit reported t).cell
  (z.1,-z.2)

private def flip (z : Cell) : Cell := (-z.1,-z.2)

private theorem convert (t : Nat) : scan t = flip (track t).cell := by
  unfold scan
  rw [show reported = Mirror.word band.word from rfl,Mirror.blank]
  rfl

/-- An even board of side 2m, with its origin at index (m,m). -/
def onBoard (m : Int) (z : Cell) : Prop :=
  -m ≤ z.1 ∧ z.1 < m ∧ -m ≤ z.2 ∧ z.2 < m

/-- Before the first exit, the initial point and all in-bounds landings
are exactly the departures at times 0 ≤ t < T. -/
def History (T : Nat) (z : Cell) : Prop := ∃ t < T, scan t = z

def Census (m : Int) (T area : Nat) : Prop :=
  (∀ t, t < T → onBoard m (scan t)) ∧
  scan T = (-m-1,2-m) ∧ ¬ onBoard m (scan T) ∧
  (∃ cells : List Cell, cells.Nodup ∧ cells.length = area ∧
    ∀ z, z ∈ cells ↔ History T z) ∧
  (∀ z, History T z → -m ≤ z.1 ∧ z.1 ≤ 2 ∧ -m ≤ z.2 ∧ z.2 ≤ 2) ∧
  History T (2,2) ∧ History T (-m,-m)

/-- For every square board of side 8 + 4n the first exit follows
345 + 180n moves, after exactly 42 + 18n distinct sites. -/
theorem census (n : Nat) : Census (4+2*(n:Int)) (345+180*n) (42+18*n) := by
  have bound (t : Nat) (ht : t < 345+180*n) :=
    bounds n _ ((exact_footprint n _).mpr ⟨t,ht,rfl⟩)
  have exit : scan (345+180*n) = (-(4+2*(n:Int))-1,2-(4+2*(n:Int))) := by
    have cell : (track 345).cell = (5,2) := (Comparison.state_at seg345).1
    have h := translated n 0
    rw [Nat.add_zero,Nat.add_zero,cell] at h
    rw [convert,h]
    simp [flip,shift]
    omega
  refine ⟨?_,exit,?_,⟨(footprint n).map flip,?_,?_,?_⟩,?_,?_,?_⟩
  · intro t ht
    have := bound t ht
    rw [convert]
    simp [onBoard,flip]
    omega
  · rw [exit]
    simp [onBoard]
    omega
  · refine List.Pairwise.map _ ?_ (distinct n)
    exact fun a b ne e => ne (by simpa [flip,Prod.ext_iff] using e)
  · rw [List.length_map,size]
  · intro z
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (exact_footprint n x).mp hx
      exact ⟨t,ht,convert t⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(exact_footprint n _).mpr ⟨t,ht,rfl⟩,(convert t).symm⟩
  · rintro z ⟨t,ht,rfl⟩
    have := bound t ht
    rw [convert]
    simp [flip]
    omega
  · obtain ⟨t,ht,h⟩ := (exact_footprint n _).mp (extremes n).1
    exact ⟨t,ht,by rw [convert,h]; decide⟩
  · obtain ⟨t,ht,h⟩ := (exact_footprint n _).mp (extremes n).2
    exact ⟨t,ht,by rw [convert,h]; rfl⟩

/-- The smallest axis-aligned box enclosing the pre-exit history is a
square of the given side. The two visits witness sharpness in both axes. -/
def ExactSquare (T side : Nat) : Prop :=
  ∃ lo : Int, (∀ z, History T z →
    lo ≤ z.1 ∧ z.1 < lo + side ∧ lo ≤ z.2 ∧ z.2 < lo + side) ∧
    History T (lo,lo) ∧ History T (lo + side - 1,lo + side - 1)

theorem dimensions (n : Nat) : ExactSquare (345+180*n) (7+2*n) := by
  obtain ⟨_,_,_,_,bound,top,bottom⟩ := census n
  refine ⟨-(4+2*(n:Int)),?_,bottom,?_⟩
  · intro z hz
    have := bound z hz
    omega
  · rw [show -(4+2*(n:Int)) + ((7+2*n : Nat):Int) - 1 = 2 by omega]
    exact top

/-- McNamara's 4,096 by 4,096 scan, row 8069. Both occupied coordinate
ranges are [−2048,2], hence both dimensions are 2,051. -/
theorem archived : Census 2048 184305 18438 := by
  exact census 1022

theorem archived_dimensions : ExactSquare 184305 2051 := dimensions 1022

end AtlasFrontier.Verified.LLLLLLRRRRLRL.Exit
