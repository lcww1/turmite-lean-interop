import GapReturn.Seed

/-! A complete two-parameter classification for a primitive rule and a single mark. -/
namespace AtlasFrontier.LastFailure.GapReturn
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle FinalR.LLR
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

private def H (r : Nat) : Int := if r < 13 then 0 else 1
private def L (r : Nat) : Int := if r < 17 then 1 else 2

private theorem shape {r : Nat} (hr : r < 18) :
    axis.Edges band.word (39+r) 18 (H r) (L r) := by
  have ok : (Single.plan.all fun g =>
      g.check Single.broad 18 (Single.path ++ Single.path.map (shift (-1,-1) 1))) = true :=
    by decide +kernel
  have faces : ((List.range 18).all fun i => Single.plan.any fun g =>
      decide (g.lo ≤ i ∧ i < g.stop ∧ axis.high g.box = H i ∧ axis.low g.box = L i)) = true :=
    by decide +kernel
  obtain ⟨g,m,cond⟩ := List.any_eq_true.mp (List.all_eq_true.mp faces r (List.mem_range.mpr hr))
  obtain ⟨lo,hi,h,l⟩ := of_decide_eq_true cond
  have bounds := Profile.sound (Single.walk.twice clock.events) (List.all_eq_true.mp ok g m)
  rw [← h,← l]
  exact Diagonal.edges (by decide) (bounds.2.2 _ lo hi).1

/-- Successful starts at a given positive multiplier. -/
def Schedule (n m S : Nat) : Prop :=
  (m = 1 ∧ 39 ≤ S ∧ S ≤ 51) ∨ (56 ≤ S ∧ (74 ≤ S ∨ (S < 70 ∧ m ≤ n) ∨ m < n))

/-- Existence of a rectangle for the actual seeded ant at that multiplier. -/
def Pass (n m S : Nat) : Prop := ∃ W, Test (seeded n) S (18*m) (scale (-1,-1) m) W

variable {n m S : Nat}

/-- At any blank-admissible start the relevant corner can be reached exactly
when the schedule excludes it. The copy index in the sweep can be unbounded. -/
private theorem contact {r k : Nat} (hn : 3 ≤ n) (hm : 0 < m)
    (hr : r < 18) (time : S = 39+r+18*k)
    (valid : 56 ≤ S ∨ (18*m = 18 ∧ 39 ≤ S ∧ S ≤ 51)) :
    axis.Reached (H r+k*axis.u+((m-1:Nat):Int)*axis.u) (L r+k*axis.u) m (ink n) ↔
      ¬ Schedule n m S := by
  simp [axis,Diagonal.u,Diagonal.Reached,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,
      Diagonal.wx,Diagonal.wy,Diagonal.sx,Diagonal.sy,ink,Schedule,H,L]
  constructor
  · rintro ⟨j,x,y⟩
    have enough : j = 0 ∨ (m:Int) ≤ (j:Int)*m := by
      by_cases h : j = 0
      · exact Or.inl h
      · apply Or.inr
        simpa using Int.mul_le_mul_of_nonneg_right
          (show (1:Int) ≤ j by omega) (Int.natCast_nonneg m)
    rcases enough with e|e
    · subst j
      simp at x y
      split at x <;> split at y <;> omega
    · split at x <;> split at y <;> omega
  · intro bad
    refine ⟨0,?_⟩
    simp
    split <;> split <;> omega

theorem classification (hn : 3 ≤ n) (hm : 0 < m) (S : Nat) :
    Pass n m S ↔ Schedule n m S := by
  have ok : (∃ W, Rectangle band.word S (18*m) (scale axis.d m) W) ↔
      56 ≤ S ∨ (18*m = 18 ∧ 39 ≤ S ∧ S ≤ 51) := by
    rw [rectangles]
    exact and_iff_right ⟨m,hm,rfl,rfl⟩
  by_cases valid : 56 ≤ S ∨ (18*m = 18 ∧ 39 ≤ S ∧ S ≤ 51)
  · let r := (S-39)%18
    let k := (S-39)/18
    have hr : r < 18 := Nat.mod_lt _ (by decide)
    have time : S = 39+r+18*k := by
      have := Nat.mod_add_div (S-39) 18
      unfold r k; omega
    have e := (shape hr).later (fun t ht => clock.events t (by omega)) k
    rw [← time] at e
    have edge := e.multiple (fun t ht => clock.events t (by omega)) (by decide) (by decide) hm
    have touch := contact hn hm hr time valid
    constructor
    · rintro ⟨W,cert⟩
      obtain ⟨b,miss⟩ := (remove hn hm).mp cert
      by_cases pass : Schedule n m S
      · exact pass
      exact False.elim (miss (edge.forced b (fun t ht => (zone t (by omega)).2)
        (idle hn) (touch.mpr pass)))
    · intro pass
      obtain ⟨W,b⟩ := ok.mpr valid
      obtain ⟨V,h⟩ := Rectangle.hull_exists band.word S b.positive
      have tight : Rectangle band.word S (18*m) (scale axis.d m) V := by
        have copy : Rectangle band.word S (18*m*1) (scale (scale axis.d m) 1) W := by
          simpa [scale] using b
        exact copy.reduce_lag b.readings b.positive b.moves (by decide) h
      refine ⟨V,(remove hn hm).mpr ⟨tight,fun hit => ?_⟩⟩
      exact (touch.mp (edge.encloses (by decide) h (fun t ht => (zone t (by omega)).1) hit).2) pass
  · constructor
    · rintro ⟨W,cert⟩
      exact False.elim (valid (ok.mp ⟨W,((remove hn hm).mp cert).1⟩))
    · unfold Schedule
      omega

/-- No other lag or displacement is possible. -/
theorem all_rectangles (hn : 3 ≤ n) (S q : Nat) (v : Cell) :
    (∃ W, Test (seeded n) S q v W) ↔ ∃ m, 0 < m ∧ q = 18*m ∧
      v = scale (-1,-1) m ∧ Schedule n m S := by
  constructor
  · rintro ⟨W,r⟩
    obtain ⟨m,hm,rfl,rfl⟩ := lags hn r
    exact ⟨m,hm,rfl,rfl,(classification hn hm S).mp ⟨W,r⟩⟩
  · rintro ⟨m,hm,rfl,rfl,s⟩
    exact (classification hn hm S).mpr s

/-- All gap beginnings in the sense of LastFailure.Gap, measured from
the common observation onset. Earlier starts never pass. -/
theorem gap_starts {n m : Nat} (hn : 3 ≤ n) (hm : 0 < m) (S : Nat) :
    Gap (Pass n m) 39 S ↔ (m = 1 ∧ S = 52) ∨ (m = n ∧ S = 70) := by
  simp only [Gap,classification hn hm,Schedule]
  constructor
  · rintro ⟨⟨j,e,ok⟩,miss,u,later,good⟩
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨⟨12,by omega⟩,by omega,56,by omega⟩
    · exact ⟨⟨30,by omega⟩,by omega,74,by omega⟩

def Interrupted (n m : Nat) : Prop := ∃ S, Gap (Pass n m) 39 S

theorem interrupted_iff (hn : 3 ≤ n) (hm : 0 < m) :
    Interrupted n m ↔ m = 1 ∨ m = n := by
  simp only [Interrupted,gap_starts hn hm]
  constructor
  · rintro ⟨_,h⟩; omega
  · rintro (e|e)
    · exact ⟨52,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨70,Or.inr ⟨e,rfl⟩⟩

/-- Arbitrarily long stretches of gapless multipliers precede the return.
The word, physical initial pose and entire observation stream stay fixed. -/
theorem unbounded_return (N : Nat) :
    ∃ n, N < n ∧ 3 ≤ n ∧ (∀ t, (seeded n t).observe = (track t).observe) ∧
      ∀ m, 0 < m → (Interrupted n m ↔ m = 1 ∨ m = n) :=
  ⟨N+3,by omega,by omega,unchanged (by omega),fun _ hm => interrupted_iff (by omega) hm⟩

end AtlasFrontier.LastFailure.GapReturn
