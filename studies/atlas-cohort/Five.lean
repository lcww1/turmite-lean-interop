import Five.Starts
import Five.Third

/-! # Five simultaneous interruptions from blank

The input is the ShortMillion certificate. Import Five.Paint separately
for exact visit histories. Offsets use the observation onset 905365. -/
namespace AtlasFrontier.Five
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle ShortMillion.LRLRRLRRLRRLRLL
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

/-- A literal disagreement in some tight copy of every interrupted
lag at every one of the 32 starts. -/
def Common (z : Cell) : Prop :=
  ∀ i, 3016 ≤ i → i < 3048 → ∀ m ∈ live i,
    ∃ j l r, Clash band.word (905365+i) (610*m) (scale axis.d m) j z l r

/-- Unique over the whole peak. Individual tests can have many witnesses. -/
theorem common_iff (z : Cell) : Common z ↔ z = (-72,59) := by
  constructor
  · intro h
    have live3 : 3 ∈ live 3047 := by decide +kernel
    obtain ⟨j,l,r,c⟩ := h 3047 (by decide) (by decide) 3 live3
    have sites := ((smaller (i:=3047) (by decide) (by decide) j z l r).mp c).2.2.2
    exact sites.elim id (fun bad => by have := bad.1; omega)
  rintro rfl i lo hi m mem
  rw [(maximum i).2.2 lo hi] at mem
  have big : 3 ≤ m := by simp at mem;omega
  exact ⟨0,1,0,(shared lo hi big).2.1⟩

/-- The same cell still blocks every multiplier above the five. -/
theorem obstruction {i m : Nat} (lo : 3016 ≤ i) (hi : i < 3048) (hm : 0 < m) :
    Clash band.word (905365+i) (610*m) (scale axis.d m) 0 mark 1 0 ↔ 3 ≤ m := by
  refine ⟨fun bad => ?_,fun big => (shared lo hi big).2.1⟩
  apply Classical.byContradiction
  intro small
  have good := (at_peak lo hi hm).1.mpr (by omega)
  exact (solver.tail.failure_iff (S:=905365+i) solver.boundary (by omega) (by omega) hm).mpr
    ⟨0,mark,by decide,fun h => Nat.one_ne_zero (bad.2.1.symm.trans h),bad.1⟩ good

def lagsAt (S : Nat) := (live (S-905365)).map (610 * ·)

theorem peak (S : Nat) :
    (lagsAt S).Nodup ∧ (lagsAt S).length ≤ 5 ∧
    ((lagsAt S).length = 5 ↔ 908381 ≤ S ∧ S ≤ 908412) ∧
    (908381 ≤ S → S ≤ 908412 → lagsAt S = [1830,2440,3050,3660,4270]) := by
  have h := maximum (S-905365)
  unfold lagsAt
  rw [List.length_map]
  refine ⟨?_,h.1,by omega,?_⟩
  · exact List.Pairwise.map (610 * ·) (by intro x y h eq; omega) (distinct _)
  · intro lo hi
    rw [h.2.2 (by omega) (by omega)]
    rfl

theorem exact_lags (S q : Nat) (v : Cell) :
    TurmiteInterop.Interrupted (fun t => Good band.word t q v) S ↔
    q ∈ lagsAt S ∧ v = drift (q/610) := by
  rw [interruptions,lagsAt,List.mem_map]
  constructor
  · rintro ⟨_,m,mem,rfl,rfl⟩
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 610)]
    exact ⟨⟨_,mem,rfl⟩,rfl⟩
  rintro ⟨⟨m,mem,rfl⟩,rfl⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 610)]
  obtain ⟨hm,hit⟩ := (listed _ _).mp mem
  have := (TurmiteInterop.Interruptions.bounds (interval_bounds hm) hit).1
  exact ⟨by omega,m,mem,rfl,rfl⟩

end AtlasFrontier.Five
