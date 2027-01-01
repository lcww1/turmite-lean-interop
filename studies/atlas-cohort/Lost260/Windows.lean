import Lost260.Schedule
import GapBlank.First

/-! Partition the offsets with at least two interruptions. Only two
ranges need any information about the entrance board beyond the schedule. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Interruptions
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000
attribute [local irreducible] orbit

def Window (i : Nat) := 959 ≤ i ∧ i < 1219
def Direct (i : Nat) := 955 ≤ i ∧ i < 1229 ∨ 1483 ≤ i ∧ i < 1751
def Later (i : Nat) :=
  2011 ≤ i ∧ i < 5453 ∨ 5971 ≤ i ∧ i < 6503 ∨
  7291 ≤ i ∧ i < 7295 ∨ 7819 ≤ i ∧ i < 7823

def Common (T i : Nat) (z : Cell) :=
  ∀ m ∈ live i, GapBlank.Witness band.word (T+i) 264 axis.d m z
def AllFailed (T i : Nat) (z : Cell) :=
  GapBlank.Explains band.word (T+i) 264 axis.d z
def Loss (T i : Nat) :=
  2 ≤ (live i).length ∧ (∃ z, Common T i z) ∧ ¬∃ z, AllFailed T i z

variable {T i : Nat} {z : Cell}

/-- Shrinking to a smaller time interval can only remove possible interruptions. -/
def possible (a b : Nat) := candidates.filter fun m =>
  (pauses m).any fun e => decide (e.1 < b ∧ a < e.2)

theorem narrow {a b : Nat} (lo : a ≤ i) (hi : i < b) :
    live i ⊆ possible a b := by
  intro m mem
  obtain ⟨inList,h⟩ := List.mem_filter.mp mem
  obtain ⟨e,he,u,v⟩ := contains_iff.mp h
  exact List.mem_filter.mpr ⟨inList,List.any_eq_true.mpr ⟨e,he,by simp; omega⟩⟩

theorem crowded (many : 2 ≤ (live i).length) : Direct i ∨ Later i := by
  have gap (a b : Nat) (small : (possible a b).length < 2) : i < a ∨ b ≤ i := by
    by_cases h : a ≤ i ∧ i < b
    · have := List.Nodup.length_le_of_subset (distinct i) (narrow h.1 h.2)
      omega
    omega
  have g1 := gap 0 955 (by decide)
  have g2 := gap 1229 1483 (by decide)
  have g3 := gap 1751 2011 (by decide)
  have g4 := gap 5453 5971 (by decide)
  have g5 := gap 6503 7291 (by decide)
  have g6 := gap 7295 7301 (by decide)
  have g7 := gap 7301 7819 (by decide)
  have g8 := gap 7823 8087 (by decide)
  have g9 := gap 8087 8351 (by decide)
  have g10 := gap 8351 8615 (by decide)
  by_cases h : 8615 ≤ i
  · rw [ended h] at many; contradiction
  unfold Direct Later
  omega

theorem pair (h : Window i) : live i = [15,16] := by
  unfold Window at h
  have sub : live i ⊆ [15,16] := narrow h.1 h.2
  have main : contains (pauses 15) i = true := by
    change contains [(955,1487),(3331,3599),(4915,5447)] i = true
    simp [contains];omega
  have other : contains (pauses 16) i = true := by
    change contains [(427,1229),(2803,2807),(3067,3605),(4387,4391),(4651,5453)] i = true
    simp [contains];omega
  have eq : live i = candidates.filter (fun m => decide (m ∈ [15,16])) := by
    apply List.filter_congr
    intro m mem
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    constructor
    · exact fun x => sub (List.mem_filter.mpr ⟨mem,x⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl) <;> assumption
  exact eq.trans (by decide)

theorem first_bound {n : Nat} (hn : 0 < n) : initialWait n ≤ 8615 := by
  have ok := interval_bounds hn
  simp only [TurmiteInterop.Interruptions.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1

theorem upper {n : Nat} (hn : 0 < n) (hi : 8615 ≤ i) :
    initialWait n ≤ i ∧ contains (pauses n) i = false := by
  refine ⟨Nat.le_trans (first_bound hn) hi,?_⟩
  cases e : contains (pauses n) i with
  | false => rfl
  | true => have := bounds (interval_bounds hn) e;omega

theorem wait_bounds {n : Nat} (h : Later i) (wait : i < initialWait n) :
    21 ≤ n ∧ (7301 ≤ i → 28 ≤ n) ∧
    initialWait n ≤ i+264*n ∧ contains (pauses n) (i+264*n) = false := by
  unfold Later at h
  have large : 21 ≤ n ∧ (7301 ≤ i → 28 ≤ n) := by
    unfold initialWait firstPass key at wait
    split at wait <;> repeat first | omega | split at wait
  refine ⟨large.1,large.2,?_⟩
  by_cases b : 26 ≤ n
  · exact upper (by omega) (by omega)
  have eq : initialWait n = 7301 ∧ pauses n = [] := by
    have f : ((List.range' 21 5).all fun m =>
      decide (initialWait m = 7301 ∧ pauses m = [])) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp f n
      (List.mem_range'.mpr ⟨n-21,by omega,by omega⟩))
  rw [eq.1,eq.2]
  exact ⟨by omega,rfl⟩

theorem anchor (h : Later i) {n : Nat} (wait : i < initialWait n) :
    ∃ m, 0 < m ∧ m ≤ n ∧ m ∈ live i ∧
    initialWait m ≤ i+264*m ∧ contains (pauses m) (i+264*m) = false := by
  obtain ⟨x,y,_⟩ := wait_bounds h wait
  by_cases k : 7819 ≤ i
  · unfold Later at h
    refine ⟨26,by decide,by have := y (by omega); omega,
      (listed _ _).mpr ⟨by decide,?_⟩,upper (by decide) (by omega)⟩
    change contains [(7819,7823)] i = true
    simp [contains];omega
  by_cases u : 2011 ≤ i ∧ i < 2021 ∨ 5971 ≤ i ∧ i < 6503 ∨ 7291 ≤ i ∧ i < 7295
  · refine ⟨19,by decide,by omega,(listed _ _).mpr ⟨by decide,?_⟩,?_,?_⟩
    · change contains [(2011,5453),(5971,6503),(7291,7295)] i = true
      simp [contains];omega
    · change 1487 ≤ _;omega
    · change contains [(2011,5453),(5971,6503),(7291,7295)] _ = false
      simp [contains];omega
  unfold Later at h
  refine ⟨20,by decide,by omega,(listed _ _).mpr ⟨by decide,?_⟩,?_,?_⟩
  · change contains [(1483,1487),(1747,5453),(5707,6503),(6763,6767),(7027,7301)] i = true
    simp [contains];omega
  · change 1223 ≤ _;omega
  · change contains [(1483,1487),(1747,5453),(5707,6503),(6763,6767),(7027,7301)] _ = false
    simp [contains];omega

variable (c : ArrivalWithMarks T)
include c

theorem common_iff :
    Common T i z ↔ GapBlank.Shared band.word (T+i) 264 axis.d z := by
  constructor
  · intro all m hm h
    have := (interrupted_at c (T+i) m hm).mp h
    exact all m ((listed _ _).mpr ⟨hm,by simpa using this.2⟩)
  · intro all m mem
    obtain ⟨hm,h⟩ := (listed _ _).mp mem
    exact all m hm ((interrupted_at c (T+i) m hm).mpr ⟨by omega,by simpa⟩)

theorem restrict (all : AllFailed T i z) : Common T i z := by
  intro m mem
  obtain ⟨hm,h⟩ := (listed _ _).mp mem
  exact all m hm (fun test => by
    have := ((multiples c i m hm).mp test).2
    simp [h] at this)

/-- On the four later ranges, a live test at 19, 20 or 26 covers
every initial wait by nesting. This also applies to an empty intersection. -/
theorem remains (h : Later i) : Common T i z ↔ AllFailed T i z := by
  refine ⟨fun shared => ?_,restrict c⟩
  apply GapBlank.extend (selected:=fun n => n ∈ live i)
    (fun t ht => (solver c).tail.tr t (by omega)) (by decide) (by decide) shared
  intro n hn bad no
  have wait : i < initialWait n := by
    apply Nat.lt_of_not_ge
    intro le
    apply bad
    apply (multiples c i n hn).mpr
    exact ⟨le,Bool.eq_false_iff.mpr fun r => no ((listed _ _).mpr ⟨hn,r⟩)⟩
  obtain ⟨m,hm,le,mem,next⟩ := anchor h wait
  refine ⟨?_,m,hm,le,mem,?_⟩
  · rw [Nat.add_assoc];exact (multiples c _ n hn).mpr (wait_bounds h wait).2.2
  · rw [Nat.add_assoc];exact (multiples c _ m hm).mpr next

end AtlasFrontier.LastFailure.Lost260
