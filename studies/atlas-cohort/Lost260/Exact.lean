import Lost260.Removal

/-! The eight extra nonzero cells needed for the exact witness lists.
The equivalence in `extra_iff` is relative to the entrance and marked exterior. -/
namespace AtlasFrontier.LastFailure.Lost260
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] orbit

open TurmiteInterop.Itinerary (scale)
variable {T i m : Nat} {z : Cell}

def inner : List Cell :=
  [(-66,280),(-66,281),(-65,281),(-64,282),(-64,283),(-63,283),(-66,282),(-65,283)]
def Extra (T : Nat) := ∀ z ∈ inner, Ink T z

def westList (i : Nat) : List Cell :=
  if i < 965 then [(-96,250),(-96,251)]
  else if i < 1121 then [(-96,251)]
  else [(-96,251),(-95,251)]

def eastList (i : Nat) : List Cell :=
  if i < 965 then [(-66,282),(-66,283)]
  else if i < 1121 then [(-66,283)]
  else [(-66,283),(-65,283)]

def common (i : Nat) := westList i ++ eastList i

theorem lists (h : Window i) :
    (West i z ↔ z ∈ westList i) ∧ (East i z ↔ z ∈ eastList i) := by
  rcases z with ⟨x,y⟩
  unfold Window at h
  unfold West East highAt lowAt westList eastList
  by_cases a : i < 965
  · simp [a,show i < 1121 by omega,show ¬i < 959 by omega];omega
  have p := h.2
  by_cases b : i < 1121 <;>
    simp [a,b,p,show ¬i < 959 by omega,show i < 1223 by omega] <;> omega

variable (c : ArrivalWithMarks T)
include c

theorem exact_sites (ex : Extra T) (h : Window i) (z : Cell) : Common T i z ↔ z ∈ common i := by
  rw [sites_iff c h,common,List.mem_append,← (lists h).1,← (lists h).2]
  refine ⟨by rintro (⟨w,_⟩|⟨w,_⟩);exact .inl w;exact .inr w,?_⟩
  rintro (w|w)
  · refine .inl ⟨w,ex _ ?_,ex _ ?_⟩
    all_goals
      have mem := (lists h).1.mp w
      unfold westList at mem
      split at mem
      · simp at mem
        rcases mem with rfl|rfl <;> decide
      split at mem
      · simp at mem;subst z;decide
      simp at mem
      rcases mem with rfl|rfl <;> decide
  refine .inr ⟨w,?_⟩
  have mem := (lists h).2.mp w
  by_cases a : z = (-66,283)
  · subst z;exact ((solver c).boundary.marked _ (by decide)).2
  apply ex
  unfold eastList at mem
  split at mem
  · simp [a] at mem;subst z;decide
  split at mem
  · simp [a] at mem
  simp [a] at mem;subst z;decide

/-- Necessity uses only the two outside pieces of the loss interval. -/
theorem extra_iff : Extra T ↔ ∀ i, Window i → ∀ z, Common T i z ↔ z ∈ common i := by
  refine ⟨fun ex _ h => exact_sites c ex h,?_⟩
  intro all
  have left {n : Nat} {u : Cell} (h : Window n) (mem : u ∈ westList n) :
      Ink T (partner 15 u) ∧ Ink T (partner 16 u) := by
    have b := (all n h u).mpr (List.mem_append.mpr (.inl mem))
    have w := (lists h).1.mpr mem
    exact ⟨(west_pair c h w (.inl rfl)).mp (b 15 (by rw [pair h];decide)),
      (west_pair c h w (.inr rfl)).mp (b 16 (by rw [pair h];decide))⟩
  have right {n : Nat} {u : Cell} (h : Window n) (mem : u ∈ eastList n) : Ink T u := by
    have b := (all n h u).mpr (List.mem_append.mpr (.inr mem))
    exact (east_pair c h ((lists h).2.mpr mem) (.inl rfl)).mp
      (b 15 (by rw [pair h];decide))
  have a := left (n:=959) (u:=(-96,250)) (by unfold Window;decide) (by decide)
  have b := left (n:=959) (u:=(-96,251)) (by unfold Window;decide) (by decide)
  have d := left (n:=1121) (u:=(-95,251)) (by unfold Window;decide) (by decide)
  intro z mem
  simp [inner] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.1
  · exact b.1
  · exact d.1
  · exact a.2
  · exact b.2
  · exact d.2
  · exact right (n:=959) (by unfold Window;decide) (by decide)
  · exact right (n:=1121) (by unfold Window;decide) (by decide)

theorem simultaneous (ex : Extra T) (h : Window i) :
    (∃ z, Common T i z ∧ EqualInside T i z) ∧
    (∃ z, Common T i z ∧ Outside T i z) := by
  have w : West i (-96,251) := by
    have x := hBounds h
    have y := lBounds h
    unfold West;dsimp;omega
  have e : East i (-66,283) := by
    have x := hBounds h
    have y := lBounds h
    unfold East;dsimp;omega
  have a := (exact_sites c ex h _).mpr (List.mem_append.mpr (.inl ((lists h).1.mp w)))
  exact ⟨⟨_,a,west c h w a⟩,⟨_,survivor c h,east c h e⟩⟩

omit c in
theorem counts :
    let times := List.range' 959 260
    times.length = 260 ∧ (times.filter (fun i => reject i == 17)).length = 6 ∧
    (times.filter (fun i => reject i == 19)).length = 254 ∧
    (times.flatMap westList).length = 364 ∧ (times.flatMap eastList).length = 364 ∧
    (times.flatMap common).length = 728 ∧
    (times.all fun i => decide ((common i).Nodup)) = true := by decide +kernel


/-- Only two extra readings determine whether the western mechanism is
present throughout. The eastern mechanism already follows from the boundary. -/
def WestAnchor (T : Nat) := Ink T (-66,281) ∧ Ink T (-64,283)

theorem both_iff : WestAnchor T ↔ ∀ i, Window i →
    (∃ z, Common T i z ∧ EqualInside T i z) ∧ (∃ z, Common T i z ∧ Outside T i z) := by
  constructor
  · intro extra i h
    have w : West i (-96,251) := by
      have x := hBounds h
      have y := lBounds h
      unfold West;dsimp;omega
    have e : East i (-66,283) := by
      have x := hBounds h
      have y := lBounds h
      unfold East;dsimp;omega
    have a := (sites_iff c h (z:=(-96,251))).mpr (.inl ⟨w,extra⟩)
    exact ⟨⟨_,a,west c h w a⟩,⟨_,survivor c h,east c h e⟩⟩
  intro both
  have h : Window 965 := by unfold Window;decide
  obtain ⟨⟨z,a,inside,_⟩,_⟩ := both _ h
  rcases (sites_iff c h).mp a with ⟨w,p⟩|⟨e,_⟩
  · have mem := (lists h).1.mp w
    change z ∈ [(-96,251)] at mem
    simp only [List.mem_singleton] at mem
    subst z
    exact p
  exact (east c h e 0 inside).elim

/-- Among *failed* positive multiples the one that first rejects any
shared cell is exactly the least multiplier that has never passed. -/
theorem first_rejection (h : Window i) (all : Common T i z) :
    let bad := fun n => ¬ GapBlank.Trial band.word 264 axis.d n (T+i) ∧
      ¬ GapBlank.Witness band.word (T+i) 264 axis.d n z
    bad (reject i) ∧ ∀ n, 0 < n → bad n → reject i ≤ n := by
  refine ⟨⟨(waiting c h).1 _ (Nat.le_refl _),removed c h all⟩,?_⟩
  intro n pos bad
  apply Nat.le_of_not_lt
  intro lt
  have first := (first_wait h).2.2 n pos lt
  apply bad.2
  apply all n
  refine (listed _ _).mpr ⟨pos,?_⟩
  cases e : TurmiteInterop.Interruptions.contains (pauses n) i with
  | true => rfl
  | false => exact (bad.1 ((multiples c _ n pos).mpr ⟨first,e⟩)).elim

/-- Absolute physical starts, with no mention of the entrance clock,
the finite table, the search horizon or a chosen range of multipliers. -/
def LossAt (S : Nat) :=
  (∃ m n : Nat, 0 < m ∧ m < n ∧
    TurmiteInterop.Interrupted (GapBlank.Trial band.word 264 axis.d m) S ∧
    TurmiteInterop.Interrupted (GapBlank.Trial band.word 264 axis.d n) S) ∧
  (∃ z, GapBlank.Shared band.word S 264 axis.d z) ∧
  ¬∃ z, GapBlank.Explains band.word S 264 axis.d z

theorem physical (S : Nat) : LossAt S ↔ T+959 ≤ S ∧ S < T+1219 := by
  constructor
  · rintro ⟨⟨m,n,pos,lt,a,b⟩,⟨v,both⟩,none⟩
    have ma := (interrupted_at c S m pos).mp a
    have nb := (interrupted_at c S n (by omega)).mp b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ma.1
    rw [Nat.add_sub_cancel_left] at ma nb
    have hm := (listed j m).mpr ⟨pos,ma.2⟩
    have hn := (listed j n).mpr ⟨by omega,nb.2⟩
    have size : 2 ≤ (live j).length := by
      have sub : [m,n] ⊆ live j := by
        intro x hx
        simp at hx
        rcases hx with rfl|rfl <;> assumption
      exact List.Nodup.length_le_of_subset (by simp;omega) sub
    exact (exact_times c _).mp ⟨j,rfl,size,⟨v,(common_iff c).mpr both⟩,none⟩
  intro range
  obtain ⟨j,rfl,_,⟨v,both⟩,none⟩ := (exact_times c S).mpr range
  have h : Window j := by unfold Window;omega
  have act (n : Nat) (mem : n ∈ live j) :
      TurmiteInterop.Interrupted (GapBlank.Trial band.word 264 axis.d n) (T+j) := by
    obtain ⟨hn,hit⟩ := (listed _ _).mp mem
    exact (interrupted_at c _ n hn).mpr ⟨by omega,by simpa⟩
  exact ⟨⟨15,16,by decide,by decide,act 15 (by rw [pair h];decide),
    act 16 (by rw [pair h];decide)⟩,⟨_,(common_iff c).mp both⟩,none⟩

omit c in
theorem proposed (hit : ArrivalWithMarks 42917485) (S : Nat) :
    LossAt S ↔ 42918444 ≤ S ∧ S < 42918704 := physical hit S

end AtlasFrontier.LastFailure.Lost260
