import Lost260.Sites

/-! The first waiting test removes every shared witness. An equal
comparison inside the hull and exclusion from the entire sweep are distinct. -/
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

def reject (i : Nat) : Nat := if i < 965 then 17 else 19

/-- This multiplier has not passed even once. Every smaller positive
multiplier already passed by this clock. -/
theorem first_wait (h : Window i) : 0 < reject i ∧ i < initialWait (reject i) ∧
    ∀ n, 0 < n → n < reject i → initialWait n ≤ i := by
  unfold Window at h
  unfold reject
  split
  · refine ⟨by decide,by change i < 965;omega,?_⟩
    intro n hn lt
    simp [initialWait,firstPass,key,show min n 35 ≤ 16 by omega]
    omega
  · refine ⟨by decide,by change i < 1487;omega,?_⟩
    intro n hn lt
    unfold initialWait firstPass key
    repeat first | omega | split

def EqualInside (T i : Nat) (z : Cell) :=
  InCopy band.word (T+i) (264*reject i) (drift (reject i)) 0 z ∧
  (orbit band.word (T+i)).symbols z = 0 ∧
  (orbit band.word (T+i+264*reject i)).symbols (partner (reject i) z) = 0

def Outside (T i : Nat) (z : Cell) :=
  ∀ j, ¬ InCopy band.word (T+i) (264*reject i) (drift (reject i)) j z

variable (c : ArrivalWithMarks T)
include c

theorem waiting (h : Window i) :
    (∀ S, S ≤ T+i → ¬ Good band.word S (264*reject i) (drift (reject i))) ∧
    (∀ n, 0 < n → n < reject i → ∃ S, S ≤ T+i ∧ Good band.word S (264*n) (drift n)) := by
  obtain ⟨pos,wait,earlier⟩ := first_wait h
  refine ⟨fun t ht pass => ?_,?_⟩
  · have := ((fixed c t _ pos).mp pass).1
    omega
  intro n hn lt
  refine ⟨T + initialWait n,Nat.add_le_add_left (earlier n hn lt) _,(multiples c _ n hn).mpr
    ⟨Nat.le_refl _,?_⟩⟩
  cases e : TurmiteInterop.Interruptions.contains (pauses n) (initialWait n) with
  | false => rfl
  | true => have := TurmiteInterop.Interruptions.bounds (interval_bounds hn) e;omega

theorem west (h : Window i) (w : West i z) (all : Common T i z) : EqualInside T i z := by
  have x := hBounds h
  have y := lBounds h
  have g := w
  unfold West at g
  have off := (idle z).mpr (by omega)
  have translated : axis.idle (partner (reject i) z) := by rw [idle,coords];dsimp;omega
  have far : (orbit band.word T).symbols (partner (reject i) z) = 0 := by
    rw [coords]
    apply clearSite c
    · dsimp;omega
    · have early : i < 965 → highAt i = -124 := by intro h;unfold highAt;rw [ite_eq_left (by omega)]
      unfold Limits reject;dsimp;split <;> omega
  refine ⟨?_,((solver c).tail.unchanged off (by omega)).trans (west_clear c h w),
    ((solver c).tail.unchanged translated (by omega)).trans far⟩
  obtain ⟨j,l,r,bad⟩ := all 15 (by rw [pair h];decide)
  have e := (sides c (direct h)).multiple (m:=15) (fun t ht => (solver c).tail.tr t (by omega))
    (solver c).tail.pos (by decide) (by decide)
  have late : T+256 ≤ T+i := by unfold Window at h;omega
  have bd := (e.copy_bounds (solver c).tail late bad.1).2
  rw [Y,show axis.u = 2 by decide] at bd
  have zero : j = 0 := by omega
  subst j
  obtain ⟨B,b,v,hv,rfl⟩ := bad.1
  have big : 15 ≤ reject i := by unfold reject;split <;> decide
  obtain ⟨A,a⟩ := hull_exists band.word (T+i) (show 0 < 264*reject i by omega)
  refine ⟨A,a,v,b.minimal _ (panel_closed A) (fun k hk => a.cover k (by omega)) _ hv,?_⟩
  rw [shift_zero,shift_zero]

theorem east (h : Window i) (w : East i z) : Outside T i z := by
  have x := hBounds h
  have y := lBounds h
  unfold East at w
  have late : T+256 ≤ T+i := by unfold Window at h;omega
  have e := (sides c (direct h)).multiple (fun t ht => (solver c).tail.tr t (by omega))
    (solver c).tail.pos (by decide) (first_wait h).1
  intro j mem
  have bd := e.copy_bounds (solver c).tail late mem
  rw [X,Y,show axis.u = 2 by decide] at bd
  unfold reject at bd
  split at bd <;> omega

theorem mechanisms (h : Window i) (all : Common T i z) :
    (West i z ∧ EqualInside T i z) ∨ (East i z ∧ Outside T i z) := by
  rcases strips c h all with w|w
  · exact .inl ⟨w,west c h w all⟩
  exact .inr ⟨w,east c h w⟩

theorem removed (h : Window i) (all : Common T i z) :
    ¬ GapBlank.Witness band.word (T+i) 264 axis.d (reject i) z := by
  rintro ⟨j,l,r,mem,rfl,rfl,ne⟩
  rcases mechanisms c h all with ⟨_,_,e,f⟩|⟨_,out⟩
  · exact ne (e.trans f.symm)
  exact out j mem

theorem empty (h : Window i) : ¬∃ z, AllFailed T i z := by
  rintro ⟨v,all⟩
  exact removed c h (restrict c all)
    (all (reject i) (first_wait h).1 ((waiting c h).1 _ (Nat.le_refl _)))

/-- No interior ink assumption is needed for the exact set of loss times. -/
theorem loss_iff (i : Nat) : Loss T i ↔ 959 ≤ i ∧ i < 1219 := by
  constructor
  · rintro ⟨many,⟨v,shared⟩,none⟩
    rcases crowded many with h|h
    · exact isolated c h shared
    exact (none ⟨v,(remains c h).mp shared⟩).elim
  intro h
  exact ⟨by rw [pair h];decide,⟨_,survivor c h⟩,empty c h⟩

theorem exact_times (S : Nat) :
    (∃ i, S = T+i ∧ Loss T i) ↔ T+959 ≤ S ∧ S < T+1219 := by
  simp only [loss_iff c]
  constructor
  · rintro ⟨i,rfl,h⟩;omega
  intro h
  exact ⟨S-T,by omega,by omega⟩

end AtlasFrontier.LastFailure.Lost260
