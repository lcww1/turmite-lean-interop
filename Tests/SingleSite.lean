module

public import TurmiteInterop.SteadyEntry

/-! Sharpness checks for Merlin's generalised last-departure criterion. -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Tests.SingleSite
open Steady

def east : Pos 1 := fun _ => 1
def origin : Pos 1 := fun _ => 0

/-- Stay, move east, stay, move east. Every write erases the cell. -/
def erase : Machine 1 2 2 where
  next q _ := q+1
  write _ _ := 0
  move q _ := if q = 0 then origin else east
  unit q _ i := by split <;> simp [origin,east]

def mark : Config 1 2 2 := ⟨origin,0,fun x => if x 0 = 0 then 1 else 0⟩

theorem irreversible : ¬ Function.Injective (Steady.step erase) := by
  intro inj
  have eq := ((Steady.injective_iff.mp inj) 0 0 0 1 rfl).2 rfl
  exact (by decide : (0 : Fin 2) ≠ 1) eq.2

private theorem clean (i : Nat) : (Steady.run erase mark (i+1)).board = fun _ => 0 := by
  induction i with
  | zero =>
    funext x
    have zero : x = origin ↔ x 0 = 0 := by
      refine ⟨fun e => by rw [e]; rfl,fun h => ?_⟩
      funext j
      rw [show j = 0 by omega]; exact h
    simp [Steady.run,Steady.step,erase,mark,zero]
  | succ i ih =>
    rw [Steady.run]
    simp only [Steady.step,ih]
    funext x; split <;> rfl

/-- Actual nonzero drift, a positive exact onset, and an immediate reread.
The previous address is determined by the new state. The write loses the read. -/
theorem erased_entry : Entry erase mark 2 east 0 ∧ ¬ Last erase mark 0 := by
  have zero (i : Nat) : (Steady.run erase mark (i+1)).read = 0 := by
    rw [Config.read,clean]
  have pose (i : Nat) :
      (Steady.run erase mark (i+2)).state = (Steady.run erase mark i).state ∧
      (Steady.run erase mark (i+2)).pos = Steady.shift (Steady.run erase mark i).pos east := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have advance (j : Nat) : Steady.run erase mark (j+1) =
          Steady.step erase (Steady.run erase mark j) := rfl
      rw [show i+1+2 = i+2+1 by omega,advance (i+2),advance i]
      simp only [Steady.step,ih.1,ih.2]
      exact ⟨rfl,shift_right _ _ _⟩
  refine ⟨⟨?_,?_⟩,fun last => last 1 (by decide) rfl⟩
  · rintro (_|i) hi
    · omega
    · exact Prod.ext (Prod.ext (pose (i+1)).2 (pose (i+1)).1)
        ((zero (i+2)).trans (zero i).symm)
  · intro eq
    have h : (Steady.run erase mark 2).read = 1 := congrArg Prod.snd eq
    exact (by decide : (0 : Fin 2) ≠ 1) ((zero 1).symm.trans h)

/-- Move east and swap control with the read symbol. Two different incoming
controls can give the same future even when both pre-write reads coincide. -/
def swap : Machine 1 2 2 where
  next _ a := a
  write q _ := q
  move _ _ := east
  unit _ _ _ := by simp [east]

theorem swap_injective : Function.Injective (Steady.step swap) := by
  rw [Steady.injective_iff]
  exact fun _ _ _ _ eq => ⟨rfl,fun h => ⟨h,eq⟩⟩

def walker (q : Fin 2) : Config 1 2 2 := ⟨origin,q,fun _ => 0⟩

theorem same_read : (walker 0).read = (walker 1).read ∧
    event (walker 0) ≠ event (walker 1) ∧
    TurmiteInterop.SingleSite.Same (single swap) (pack (Steady.step swap (walker 0)))
      (pack (Steady.step swap (walker 1))) := by
  refine ⟨rfl,fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun e => e.1.2) h),?_⟩
  rw [TurmiteInterop.SingleSite.same_iff]
  refine ⟨rfl,fun i => ?_⟩
  rw [← pack_run]
  have moves (n : Nat) :
      (Steady.run swap (Steady.step swap (walker 0)) n).pos 0 = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Steady.run]
      change (Steady.run swap (Steady.step swap (walker 0)) n).pos 0 + 1 = _
      rw [ih]; omega
  have miss : (Steady.run swap (Steady.step swap (walker 0)) i).pos ≠ origin := by
    intro h
    have z := moves i
    rw [h] at z
    simp [origin] at z
    omega
  change (Steady.step swap (walker 0)).board (Steady.run swap (Steady.step swap (walker 0)) i).pos =
    (Steady.step swap (walker 1)).board (Steady.run swap (Steady.step swap (walker 0)) i).pos
  generalize (Steady.run swap (Steady.step swap (walker 0)) i).pos = x at miss ⊢
  simp [Steady.step,walker,miss]

/-- With infinitely many head states, an injective rule can remember the
entire earlier input in its head and leave the same symbol at every site. -/
def remember : TurmiteInterop.SingleSite.Rule Nat Nat Bool where
  site := id
  next e := 2*e.1 + if e.2 then 1 else 0
  write _ := false

theorem infinite_head :
    let c : TurmiteInterop.SingleSite.Config Nat Nat Bool := ⟨1,fun _ => false⟩
    Function.Injective (TurmiteInterop.SingleSite.step remember) ∧
    TurmiteInterop.SingleSite.Last remember c ∧
    ∀ e, TurmiteInterop.SingleSite.Possible remember
      (TurmiteInterop.SingleSite.step remember c) e → e = (1,false) := by
  intro c
  have unique : Function.Injective remember.next := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    cases a <;> cases b <;> simp [remember] at eq ⊢ <;> omega
  have inj : Function.Injective (TurmiteInterop.SingleSite.step remember) := by
    apply TurmiteInterop.SingleSite.injective_iff.mpr
    intro e f eq
    rw [unique eq]
    exact ⟨rfl,fun _ => rfl⟩
  refine ⟨inj,?_,fun e h => unique ((TurmiteInterop.SingleSite.possible_of_injective inj).mp h).1⟩
  let d := TurmiteInterop.SingleSite.step remember c
  have grows (i : Nat) : 1 < (TurmiteInterop.SingleSite.run remember d i).head := by
    induction i with
    | zero => change 1 < 2; decide
    | succ i ih =>
      rw [TurmiteInterop.SingleSite.run]
      change 1 < 2 * (TurmiteInterop.SingleSite.run remember d i).head + _
      omega
  exact fun i => Nat.ne_of_gt (grows i)

end TurmiteInterop.Tests.SingleSite
