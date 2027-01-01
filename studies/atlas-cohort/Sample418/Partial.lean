import Five
import GapBlank.Shared

/-! # A wait removes a witness while another survives

Reuse the period-610 blank proof. At 272 starts only 6 and 7 are
interrupted. Each of two consecutive candidate cells has an equal
partner for multiplier 8, which is still waiting. The peak cell,
by contrast, defeats every failed test at these starts. -/
namespace AtlasFrontier.Sample418.Partial
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure LastFailure.Diagonal Rectangle GapBlank
open Five ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
open TurmiteInterop.Interruptions TurmiteInterop.Replay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Window (i : Nat) : Prop := 1520 ≤ i ∧ i < 1782 ∨ 1786 ≤ i ∧ i < 1796
def lost (i : Nat) : Cell := if i < 1782 then (-55,56) else (-56,55)
def Both (i : Nat) (z : Cell) : Prop :=
  ∀ m ∈ live i, Witness band.word (905365+i) 610 axis.d m z

variable {i : Nat}

theorem two (h : Window i) : live i = [6,7] := by
  unfold Window at h
  have checked : ((List.range' 1520 276).all fun j => decide (live j = [6,7])) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range'.mpr ⟨i-1520,by omega,by omega⟩))

theorem early (h : Window i) (m : Nat) (hm : 0 < m) (small : m < 6) :
    Good band.word (905365+i) (610*m) (drift m) := by
  unfold Window at h
  rw [multiples i m hm]
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    simp [initialWait,firstPass,pauses,key,gaps,contains] <;> omega

theorem waiting (h : Window i) (t : Nat) (ht : t ≤ 905365+i) :
    ¬ Good band.word t (610*8) (drift 8) := by
  intro pass
  have b : 905365 + 3172 ≤ t := (first 8 (by decide)).2 t pass
  unfold Window at h
  omega

def highAt (i : Nat) : Int := if i < 1782 then -567 else -560
def lowAt (i : Nat) : Int := if i < 1782 then 275 else 280

theorem sides (h : Window i) :
    axis.Edges band.word (905365+i) 610 (highAt i) (lowAt i) := by
  have step (g : Profile) (mem : g ∈ plan) (l : g.lo ≤ i-1220) (u : i-1220 < g.stop)
      (x : axis.high g.box + 2*axis.u = highAt i)
      (y : axis.low g.box + 2*axis.u = lowAt i) :
      axis.Edges band.word (905365+i) 610 (highAt i) (lowAt i) := by
    have e := (edges (a:=axis) solver.phase.positive (solver.hulls g mem _ l u)).later
      (fun t ht => solver.tail.tr t (by omega)) 2
    unfold Window at h
    rw [show 905365+(i-1220)+610*2 = 905365+i by omega] at e
    rw [← x,← y]
    exact e
  rcases h with h|h
  · have x := h.2
    rw [highAt,lowAt,ite_eq_left x,ite_eq_left x] at step ⊢
    by_cases a : i < 1525
    · exact step plan[11] (List.getElem_mem _) (by change 300 ≤ _;omega)
        (by change _ < 305;omega) (by decide) (by decide)
    by_cases b : i < 1535
    · exact step plan[12] (List.getElem_mem _) (by change 305 ≤ _;omega)
        (by change _ < 315;omega) (by decide) (by decide)
    by_cases c : i < 1637
    · exact step plan[13] (List.getElem_mem _) (by change 315 ≤ _;omega)
        (by change _ < 417;omega) (by decide) (by decide)
    by_cases d : i < 1639
    · exact step plan[14] (List.getElem_mem _) (by change 417 ≤ _;omega)
        (by change _ < 419;omega) (by decide) (by decide)
    by_cases f : i < 1705
    · exact step plan[15] (List.getElem_mem _) (by change 419 ≤ _;omega)
        (by change _ < 485;omega) (by decide) (by decide)
    by_cases g : i < 1707
    · exact step plan[16] (List.getElem_mem _) (by change 485 ≤ _;omega)
        (by change _ < 487;omega) (by decide) (by decide)
    by_cases k : i < 1741
    · exact step plan[17] (List.getElem_mem _) (by change 487 ≤ _;omega)
        (by change _ < 521;omega) (by decide) (by decide)
    · exact step plan[18] (List.getElem_mem _) (by change 521 ≤ _;omega)
        (by change _ < 562;omega) (by decide) (by decide)
  · have x : ¬ i < 1782 := by omega
    rw [highAt,lowAt,ite_eq_right x,ite_eq_right x] at step ⊢
    exact step plan[20] (List.getElem_mem _) (by change 566 ≤ _;omega)
        (by change _ < 576;omega) (by decide) (by decide)

theorem literal (h : Window i) {m : Nat} (big : 6 ≤ m)
    {z : Cell} (site : z = mark ∨ z = lost i)
    (clear : (orbit band.word 905365).symbols (shift (scale axis.d m) 1 z) = 0) :
    Clash band.word (905365+i) (610*m) (scale axis.d m) 0 z 1 0 := by
  have w := h
  unfold Window at w
  have pos : 0 < m := by omega
  have e := (sides h).multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.phase.positive pos
  have facts : axis.idle z ∧ (orbit band.word 905365).symbols z = 1 ∧ axis.Q z ∧
      axis.X z ≤ highAt i + (5:Int)*axis.u ∧ lowAt i ≤ axis.Y z := by
    rw [(Comparison.state_at seg905365).2.2]
    rcases site with rfl | rfl <;> unfold highAt lowAt <;>
      try unfold lost
    all_goals split <;> decide +kernel
  have x := facts.2.2.2.1
  have y := facts.2.2.2.2
  change _ ≤ _ + (5:Int)*35 at x
  exact (solver.tail.one_zero (z:=z) (S:=905365+i) solver.boundary (by omega) (by omega) pos
    e facts.1 facts.2.1 clear facts.2.2.1 (by change _ ≤ _ + _ * (35:Int);omega) y).2.1

theorem removed (h : Window i) : Both i (lost i) ∧
    ¬ Witness band.word (905365+i) 610 axis.d 8 (lost i) := by
  constructor
  · intro m mem
    rw [two h] at mem
    simp at mem
    refine ⟨0,1,0,literal h (by omega) (.inr rfl) ?_⟩
    rw [(Comparison.state_at seg905365).2.2]
    rcases mem with rfl|rfl <;> unfold lost <;> split <;> decide +kernel
  rintro ⟨j,l,r,bad⟩
  have w := h
  unfold Window at w
  obtain ⟨_,a,b,ne⟩ := (solver.tail.partners (S:=905365+i) (by omega) (by omega)
    (by decide : 0 < 8)).mp bad
  apply ne
  rw [← a,← b,(Comparison.state_at seg905365).2.2]
  unfold lost
  split <;> decide +kernel

theorem survives (h : Window i) : Both i mark ∧ Explains band.word (905365+i) 610 axis.d mark := by
  have works (m : Nat) (big : 6 ≤ m) : Witness band.word (905365+i) 610 axis.d m mark :=
    ⟨0,1,0,literal h big (.inl rfl) (empty_ray m (by omega))⟩
  constructor
  · intro m mem
    rw [two h] at mem
    simp at mem
    exact works m (by omega)
  · intro m hm bad
    exact works m (Nat.le_of_not_lt (fun small => bad (early h m hm small)))

/-- The sixfold test passes one of its own lags later, so only its
original copy can carry a discrepancy. -/
theorem six (h : Window i) {z : Cell} (both : Both i z) :
    axis.Blocker band.word (905365+i) 610 6 0 z := by
  obtain ⟨j,l,r,c⟩ := both 6 (by rw [two h];simp)
  unfold Window at h
  have next : Good band.word (905365+i+610*6) (610*6) (scale axis.d 6) := by
    rw [Nat.add_assoc]
    apply (multiples _ 6 (by decide)).mpr
    simp [initialWait,firstPass,pauses,key,gaps,contains]
    omega
  have b := ((solver.tail.clash_iff (S:=905365+i) (by omega) (by omega)
    (by decide : 0 < 6) next).mp c).1
  have zero : j = 0 := by
    apply Classical.byContradiction; intro ne
    exact solver.tail.no_later (by omega) (by omega) (by decide : 0 < 6) next (by omega) b
  exact zero ▸ b

/-- Among the eighteen extremal marks, only one can dominate any
nonzero partner at multiplier eight or above. It pins both edges. -/
theorem partner (h : Window i) {z : Cell} (both : Both i z)
    (m : Nat) (big : 8 ≤ m)
    (nz : (orbit band.word 905365).symbols (shift (scale axis.d m) 1 z) ≠ 0) :
    m = 8 ∧ z = lost i := by
  have w := h
  unfold Window at w
  have shape := (sides h).multiple (fun t ht => solver.tail.tr t (by omega))
    solver.tail.pos solver.phase.positive (by decide : 0 < 6)
  obtain ⟨off,_,q,hx,hy⟩ := (solver.tail.blocker_iff
    (by omega) (by omega) (by decide) shape).mp (six h both)
  rw [axis.scaled,Nat.one_mul] at nz
  obtain ⟨v,mem,x,y⟩ := solver.boundary.dominates _ (axis.forward solver.tail.pos q m)
    ((axis.line m z).mpr off) nz
  have bound : (marks.all fun u => decide (axis.Y u ≤ 610 ∧ (axis.X u ≤ -70 → axis.Y u < 590) ∧
      (axis.X u ≤ -112 → 555 ≤ axis.Y u → u = (-111,16)) ∧
      (axis.X u ≤ -105 → 560 ≤ axis.Y u → u = (-112,15)))) = true := by decide +kernel
  obtain ⟨cap,tight,a,b⟩ := of_decide_eq_true (List.all_eq_true.mp bound v mem)
  rw [axis.dx] at x
  rw [axis.dy] at y
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at hx hy
  change axis.X z ≤ highAt i + (5:Int)*35 at hx
  change axis.X v ≤ axis.X z + (m:Int)*35 at x
  change axis.Y z + (m:Int)*35 ≤ axis.Y v at y
  unfold lowAt at hy
  unfold highAt at hx
  have eq : m = 8 := by split at hy <;> split at hx <;> omega
  refine ⟨eq,?_⟩
  unfold lost
  split
  · rename_i e
    rw [ite_eq_left e] at hx hy
    have p := a (by omega) (by omega)
    subst v
    change (-112:Int) ≤ _ at x
    change _ ≤ (555:Int) at y
    change -z.2*7 ≤ _ at hx
    change _ ≤ -z.1*5 at hy
    change _ ≤ -z.2*7 + _ at x
    change -z.1*5 + _ ≤ _ at y
    apply Prod.ext <;> simp only <;> omega
  · rename_i e
    rw [ite_eq_right e] at hx hy
    have p := b (by omega) (by omega)
    subst v
    change (-105:Int) ≤ _ at x
    change _ ≤ (560:Int) at y
    change -z.2*7 ≤ _ at hx
    change _ ≤ -z.1*5 at hy
    change _ ≤ -z.2*7 + _ at x
    change -z.1*5 + _ ≤ _ at y
    apply Prod.ext <;> simp only <;> omega

/-- Adding every waiting multiplier deletes exactly one physical cell. -/
theorem exact_loss (h : Window i) (z : Cell) :
    (Both i z ∧ ¬ Explains band.word (905365+i) 610 axis.d z) ↔ z = lost i := by
  constructor
  · rintro ⟨both,no⟩
    apply Classical.byContradiction
    intro different
    apply no
    intro m pos bad
    have lower : 6 ≤ m := Nat.le_of_not_lt (fun lt => bad (early h m pos lt))
    by_cases big : 8 ≤ m
    · have w := h
      unfold Window at w
      have shape (k : Nat) (hk : 0 < k) := (sides h).multiple
        (fun t ht => solver.tail.tr t (by omega)) solver.tail.pos solver.phase.positive hk
      obtain ⟨off,ink,q,hx,hy⟩ := (solver.tail.blocker_iff
        (by omega) (by omega) (by decide) (shape 6 (by decide))).mp (six h both)
      have hit : axis.Blocker band.word (905365+i) 610 m 0 z := by
        apply (solver.tail.blocker_iff (by omega) (by omega) pos (shape m pos)).mpr
        refine ⟨off,ink,q,?_,?_⟩
        · simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at hx ⊢
          change axis.X z ≤ highAt i + (5:Int)*35 at hx
          change _ ≤ _ + _ * (35:Int)
          omega
        · simpa using hy
      have clear : (orbit band.word 905365).symbols (shift (scale axis.d m) 1 z) = 0 :=
        Classical.byContradiction fun nz => different (partner h both m big nz).2
      exact ⟨0,_,0,(solver.tail.partners (S:=905365+i) (by omega) (by omega) pos).mpr
        ⟨.inl hit,rfl,clear,ink⟩⟩
    exact both m (by rw [two h];simp;omega)
  rintro rfl
  exact ⟨(removed h).1,fun all => (removed h).2 (all 8 (by decide)
    (waiting h _ (Nat.le_refl _)))⟩

theorem partial_loss (h : Window i) :
    (∃ z, Both i z ∧ Explains band.word (905365+i) 610 axis.d z) ∧
    (∃ z, Both i z ∧ ¬ Explains band.word (905365+i) 610 axis.d z) :=
  ⟨⟨mark,survives h⟩,⟨lost i,(removed h).1,fun all =>
    (removed h).2 (all 8 (by decide) (waiting h _ (Nat.le_refl _)))⟩⟩

end AtlasFrontier.Sample418.Partial
