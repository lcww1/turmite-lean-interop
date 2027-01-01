import TwoWait.Entrance
import GapBlank.Window
import GapBlank.First

/-! Restrict the schedule to the two intervals of interest. We also
check every earlier time for multipliers 15 and above. -/
namespace AtlasFrontier.LastFailure.TwoWait
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open Diagonal
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def Window (i : Nat) := 5060 ≤ i ∧ i < 5310 ∨ 5320 ≤ i ∧ i < 5430
def low (i : Nat) := if i < 5310 then 12 else 11
def test (m : Nat) := GapBlank.Trial band.word 260 axis.d m
def Waiting (S m : Nat) := 0 < m ∧ ∀ t, t ≤ S → ¬ test m t

def block (m : Nat) : Diagonal.Band := ⟨m,if m=24 then 0 else m,[]⟩
def early (m : Nat) := if m ≤ 11 then 1788 else if m=12 then 2830
  else if m=13 then 3090 else 2570

theorem wait_check :
    (List.range' 15 10).all (fun m =>
      (block m).window axis marks plan 260 1270 5430 false) = true := by decide +kernel

theorem small_check :
    (List.range' 1 11).all (fun m =>
      (block m).window axis marks plan 260 5060 5310 true &&
        (m == 11 || (block m).window axis marks plan 260 5320 5430 true)) = true := by
  decide +kernel

theorem bookends :
    (List.range' 11 4).all (fun m =>
      decide (early m < 5060) && axis.query marks plan 260 1270 (early m) m &&
      axis.query marks plan 260 1270 18720 m) = true := by decide +kernel

variable {T i m : Nat} (c : ArrivalWithMarks T)
include c

theorem small (h : Window i) (hm : 0 < m) (lt : m < low i) : test m (T+i) := by
  unfold Window at h
  unfold low at lt
  have up : m ≤ 11 := by split at lt <;> omega
  have ok := List.all_eq_true.mp small_check m (List.mem_range'.mpr ⟨m-1,by omega,by omega⟩)
  rw [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have mem : (block m).Includes m := ⟨Nat.le_refl _,.inr (by simp [block,show m ≠ 24 by omega])⟩
  rcases h with h|h
  · exact (Diagonal.Band.window_iff (i:=i) (solver c) hm mem ok.1 (by omega) h.1 h.2).mpr rfl
  rw [ite_eq_right (show ¬ i < 5310 by omega)] at lt
  exact (Diagonal.Band.window_iff (i:=i) (solver c) hm mem
    (ok.2.resolve_left (by omega)) (by omega) h.1 h.2).mpr rfl

theorem large (h : Window i) (hm : 15 ≤ m) : Waiting (T+i) m := by
  refine ⟨by omega,?_⟩
  intro t ht passes
  have past : T+1270 ≤ t := (solver c).early t ⟨_,_,passes⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
  let n := min m 24
  have ok := List.all_eq_true.mp wait_check n
    (List.mem_range'.mpr ⟨n-15,by unfold n;omega,by unfold n;omega⟩)
  have mem : (block n).Includes m := by
    simp [Diagonal.Band.Includes,block,n]
    split <;> omega
  have pos : 0 < (block n).lo := by change 0 < min m 24;omega
  unfold Window at h
  have e := (Diagonal.Band.window_iff (i:=j) (solver c) pos mem ok
    (by omega) (by omega) (by omega)).mp passes
  contradiction

theorem near (h : Window i) (lo : low i ≤ m) (hi : m ≤ 14) :
    (∃ t, t < T+i ∧ test m t) ∧ ∃ t, T+i < t ∧ test m t := by
  unfold Window at h
  unfold low at lo
  have mid : 11 ≤ m := by split at lo <;> omega
  have ok := List.all_eq_true.mp bookends m (List.mem_range'.mpr ⟨m-11,by omega,by omega⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨⟨T+early m,by omega,((solver c).correct _ (by omega)).mpr ok.1.2⟩,
    ⟨T+18720,by omega,((solver c).correct _ (by omega)).mpr ok.2⟩⟩

end AtlasFrontier.LastFailure.TwoWait
