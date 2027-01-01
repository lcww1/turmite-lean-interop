import Short2500.LLRLRLLLLRLRLR
import Gap328.Classification
import GapBlank.Boundary

/-! From blank, exactly 86 early successes at the base lag. A second
mark changes the eventual threshold for all multipliers from ten on. -/
namespace AtlasFrontier.Short2500
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle TurmiteInterop.Replay Short16
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- If one stride puts the lower edge beyond a mark, only the
untranslated rectangle can reach that mark. -/
theorem reached_once {a : Diagonal} {H L : Int} {m : Nat} {z : Cell}
    (forward : 0 ≤ a.u) (beyond : a.Y z < L+m*a.u) :
    a.Reached H L m z ↔ a.X z ≤ H ∧ L ≤ a.Y z := by
  constructor
  · rintro ⟨j,x,y⟩
    cases j with
    | zero => simpa using And.intro x y
    | succ j =>
      have step := Int.mul_nonneg (Int.natCast_nonneg m) forward
      have extra := Int.mul_nonneg (Int.natCast_nonneg j) step
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at y
      omega
  · rintro ⟨x,y⟩
    exact ⟨0,by simpa using And.intro x y⟩

namespace LLRLRLLLLRLRLR

theorem any_rectangle (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ Good band.word S 220 band.drift :=
  Gap328.at_least_lag classified positive moves boundary observations S

theorem passing (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ 2261511 ≤ S ∧ (S < 2261597 ∨ 2261729 ≤ S) := by
  by_cases lo : 2261509 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [any_rectangle,table.query]
    simp [accepts,rows]
    omega
  constructor
  · rintro ⟨q,v,W,r⟩
    exact (lo ((any_event_iff positive (boundary.onsets observations).2.2 S).mp
      ⟨q,v,r.positive,r.readings⟩)).elim
  · omega

/-- The predecessor and heading refer to the observational onset. -/
def result : Entry := by
  refine ⟨claim,at2261508.cell,.west,plan[0].box,positive,moves,primitive,alternative,
    classified,boundary,observations,?_,?_,runs,(Comparison.state_at seg2261508).1,?_,?_⟩
  · exact (any_rectangle _).mp ((passing 2261511).mpr (by decide))
  · exact fun S h => ((passing S).mp h).1
  · have h : PowerTransfer.side (orbit band.word 2261509).heading = .west :=
      (Comparison.state_at seg2261509).2.1
    change (orbit band.word 2261509).heading = .west
    cases e : (orbit band.word 2261509).heading <;> rw [e] at h <;> first | rfl | contradiction
  · exact ((Profile.sound (g := plan[0]) (B := broad) (traced.twice observations)
      (by decide +kernel)).2.2 0 (by decide) (by decide)).1

/-- Signed axes X = y and Y = -x both increase by two. The inspected
part of the replay frame is x ∈ [-89,-80] and y ∈ [28,77]. -/
def axis : Diagonal := ⟨false,true,2,28,80,-46,true,0,0⟩
def marks : List Cell := [(-80,36),(-81,53)]

/-- Both marks matter. The nearer one obstructs phase 88 in copy zero
at the least lag. The farther one obstructs phase zero in copy one at
multiplier ten, and does not obstruct that window at multiplier nine.
This compares the mark predicates on fixed windows. -/
theorem witnesses :
    axis.passes marks plan[5].box 0 1 = false ∧
    axis.passes [(-81,53)] plan[5].box 0 1 = true ∧
    axis.passes marks plan[0].box 1 9 = true ∧
    axis.passes marks plan[0].box 1 10 = false ∧
    axis.passes [(-80,36)] plan[0].box 1 10 = true :=
  by decide +kernel

theorem exterior : axis.Exterior band.word 2261509 broad marks := by
  apply Diagonal.from_replay (P := ⟨-89,28,10,50⟩) seg2261509 _ (by decide +kernel)
  intro z q h
  simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
    Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
    Bool.false_eq_true,ite_false,ite_true,Frame.Inside,grid,Panel.Inside] at *
  omega

theorem solver : axis.Solver band.word 2261509 2 220 marks plan := by
  have tail : axis.Tail band.word 2261509 (2261509+2) 220 := by
    apply Diagonal.certified (a:=axis) (wait:=2) conflicts traced observations
      (by decide) (by decide) (by decide) exterior _ (by decide +kernel)
    intro z q h
    simp only [axis,Diagonal.Q,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,Int.mul_one,Int.natCast_zero,Int.zero_add,
      Panel.Inside,Diagonal.d,broad,shift,Bool.false_eq_true,ite_false,ite_true] at *
    omega
  have spec : Spectrum band.word 2261509 220 axis.d :=
    ⟨positive,moves,(boundary.onsets observations).2.2,
      fun hq e => classified.allowed hq e⟩
  apply Diagonal.compile (B:=broad) spec tail exterior.toBoundary traced _ (by decide +kernel)
  exact fun S h => ((passing S).mp h).1

/-- Each pair gives a half-open interval of failed offsets. A zero upper
multiplier denotes an unbounded band. -/
def bands : List Diagonal.Band :=
  [⟨1,1,[(0,2),(88,220)]⟩,⟨2,9,[(0,220)]⟩,⟨10,0,[(0,222)]⟩]

def Pass (m S : Nat) := Good band.word S (220*m) (scale (-2,2) m)

/-- After the first successful start, each multiplier is governed by
two comparisons in signed coordinates. No later translated copy needs
testing, since a single stride already passes both marks. -/
theorem two_marks {g : Profile} {i k m : Nat}
    (mem : g ∈ plan) (lo : g.lo ≤ i) (hi : i < g.stop)
    (late : 2 ≤ i+220*k) (hm : 0 < m) :
    let H := axis.high g.box + k*2 + ((m-1:Nat):Int)*2
    let L := axis.low g.box + k*2
    Pass m (2261509+i+220*k) ↔ (H < 36 ∨ 80 < L) ∧ (H < 53 ∨ 81 < L) := by
  have bounds : (plan.all fun f =>
      decide (79 ≤ axis.low f.box ∧ (2 < f.stop → 80 ≤ axis.low f.box))) = true :=
    by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp bounds g mem)
  have base : 80 ≤ axis.low g.box+(k:Int)*2 := by omega
  have a : axis.Y (-80,36) < axis.low g.box+k*axis.u+m*axis.u := by
    change (80 : Int) < axis.low g.box+k*2+m*2
    omega
  have b : axis.Y (-81,53) < axis.low g.box+k*axis.u+m*axis.u := by
    change (81 : Int) < axis.low g.box+k*2+m*2
    omega
  have eq := solver.tail.passes_iff (k:=k) solver.boundary (by omega) hm
      (solver.hulls g mem i lo hi)
  unfold Pass
  rw [show ((-2,2) : Cell) = axis.d from rfl,eq]
  simp only [Diagonal.passes,marks,Bool.not_eq_true',← Bool.not_eq_true,
    List.any_eq_true,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
    Diagonal.reaches_iff solver.tail.pos hm,reached_once (Int.le_of_lt solver.tail.pos) a,
    reached_once (Int.le_of_lt solver.tail.pos) b]
  change ¬ (((36:Int) ≤ axis.high g.box+k*2+((m-1:Nat):Int)*2 ∧ axis.low g.box+k*2 ≤ 80) ∨
    ((53:Int) ≤ axis.high g.box+k*2+((m-1:Nat):Int)*2 ∧ axis.low g.box+k*2 ≤ 81)) ↔ _
  omega

theorem multiples (i m : Nat) (hm : 0 < m) :
    Pass m (2261509+i) ↔ Diagonal.accepts bands m i := by
  apply solver.table (K:=2) hm
  · simp [bands,Diagonal.Band.Includes]
    omega
  · decide +kernel

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (2261509+i) ↔
      (m = 1 ∧ 2 ≤ i ∧ i < 88) ∨ (m < 10 ∧ 220 ≤ i) ∨ 222 ≤ i := by
  rw [multiples _ _ hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ (m = 1 ∧ 2261511 ≤ S ∧ S < 2261597) ∨
      (m < 10 ∧ 2261729 ≤ S) ∨ 2261731 ≤ S := by
  by_cases lo : 2261509 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    omega
  constructor
  · intro yes; exact (lo ((solver.all _ _ _).mp yes).1).elim
  · omega

/-- Full classification, including all positive lags and all displacements. -/
theorem spectrum (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 0 < q ∧ 220 ∣ q ∧ v = scale (-2,2) (q/220) ∧
      ((q = 220 ∧ 2261511 ≤ S ∧ S < 2261597) ∨
       (q < 2200 ∧ 2261729 ≤ S) ∨ 2261731 ≤ S) := by
  rw [solver.all]
  change _ ∧ _ ∧ _ ∧ v = scale (-2,2) (q/220) ∧ _ ↔ _
  by_cases pos : 0 < q/220
  · rw [← solver.correct _ pos]
    change _ ∧ _ ∧ _ ∧ _ ∧ Pass (q/220) (2261509+(S-2261509)) ↔ _
    rw [schedule _ _ pos]
    constructor
    · rintro ⟨lo,hq,div,d,ok⟩
      have := Nat.mul_div_cancel' div
      refine ⟨hq,div,d,?_⟩
      omega
    · rintro ⟨hq,div,d,ok⟩
      have := Nat.mul_div_cancel' div
      refine ⟨by omega,hq,div,d,?_⟩
      omega
  have bad : ¬ (0 < q ∧ 220 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor
  · intro h; exact (bad ⟨h.2.1,h.2.2.1⟩).elim
  · intro h; exact (bad ⟨h.1,h.2.1⟩).elim

def available (S : Nat) := ∃ q v, Good band.word S q v

theorem interruption :
    ¬ available 2261510 ∧
    (∀ j, j < 86 → available (2261511+j)) ∧
    (∀ j, j < 132 → ¬ available (2261597+j)) ∧
    (∀ S, 2261729 ≤ S → available S) := by
  simp only [available,passing]
  refine ⟨by decide,fun j hj => ?_,fun j hj => ?_,fun t ht => ?_⟩ <;> omega

theorem unique_gap (S : Nat) : Gap available 2261509 S ↔ S = 2261597 := by
  simp only [Gap,available,passing]
  constructor
  · rintro ⟨⟨n,eq,prev⟩,failed,_⟩
    omega
  · rintro rfl
    exact ⟨⟨87,by decide,by decide⟩,by decide,2261729,by decide,by decide⟩

theorem permanent (S : Nat) : (∀ t, S ≤ t → available t) ↔ 2261729 ≤ S := by
  constructor
  · intro good
    apply Nat.le_of_not_lt
    intro low
    have := (passing _).mp (good 2261728 (by omega))
    omega
  · intro lo t ht
    exact (passing _).mpr (by omega)

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 2261731 ≤ S := by
  constructor
  · intro good
    have := (exact_schedule 10 S (by decide)).mp (good 10 (by decide))
    omega
  · intro lo m hm
    exact (exact_schedule m S hm).mpr (Or.inr (Or.inr lo))

end LLRLRLLLLRLRLR
end AtlasFrontier.Short2500
