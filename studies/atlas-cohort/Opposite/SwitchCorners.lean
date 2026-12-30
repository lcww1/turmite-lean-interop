import Opposite.SwitchSchedule
import GapTypes.Disagreements
import GapTypes.Marked

/-! Conditional on the same entrance as the schedule, classify the
ordered symbol comparisons throughout the three interruptions. -/
namespace AtlasFrontier.LastFailure.Switch
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def ne : List Contact := [⟨1,8,38,(542,302),2⟩,⟨1,38,122,(543,302),2⟩]
def sw : List Contact := [
  ⟨4,273,339,(541,286),3⟩,⟨4,339,355,(541,285),7⟩,⟨4,355,357,(542,285),3⟩,
  ⟨5,149,215,(539,286),2⟩,⟨5,215,231,(539,285),5⟩,⟨5,231,233,(540,285),5⟩,
  ⟨5,233,273,(541,285),7⟩,⟨5,273,339,(541,284),4⟩,⟨5,339,355,(541,283),4⟩,
  ⟨5,355,357,(542,283),1⟩]

theorem coverage (m i : Nat) :
    ((∃ row ∈ ne, row.Covers m i) ↔ m = 1 ∧ 8 ≤ i ∧ i < 122) ∧
    ((∃ row ∈ sw, row.Covers m i) ↔
      (m = 4 ∧ 273 ≤ i ∧ i < 357) ∨ (m = 5 ∧ 149 ≤ i ∧ i < 357)) := by
  simp [ne,sw,Contact.Covers]
  omega

def Checked (a : Diagonal) (row : Contact) :=
  row.check a plan 124 3 (band.expand start).symbols && decide (band.frame.Inside row.cell)

theorem corners_checked :
    ne.all (Checked upper) = true ∧ sw.all (Checked lower) = true := by decide +kernel

variable {T m i : Nat} (hit : Entrance T)
include hit

private theorem locate {a : Diagonal} {M : List Cell}
    (side : a.Flank band.word T T M) (d : a.d = band.drift)
    {row : Contact} (ok : Checked a row = true) (atRow : row.Covers m i) :
    a.AtCorner band.word (T+i) (124*m) row.cell row.phase ∧ row.phase ≠ 0 := by
  simp only [Checked,Contact.check,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨hm,_,bound,off,read,ink⟩,check⟩,inside⟩ := ok
  obtain ⟨rfl,lo,hi⟩ := atRow
  let k := i/124
  let r := i%124
  have div : r+124*k = i := Nat.mod_add_div _ _
  obtain ⟨g,mem,x,y⟩ := cover r (by unfold r;omega)
  have step : Translation.Events band.word a.d 124 T := by rw [d];exact (sides hit).tr
  have edges := (Diagonal.edges (a:=a) (by decide) (hulls hit g mem r x y)).later
    (fun t ht => step t (by omega)) k
  obtain pre|post|⟨ex,ey⟩ := check k (by omega) g mem
  · omega
  · omega
  refine ⟨⟨?_,off,(side.fixed off (by omega)).trans
    ((field hit _ (Or.inl inside)).trans read)⟩,ink⟩
  rw [ex,ey,show T+i=T+r+124*k by omega]
  exact edges.multiple (fun t ht => step t (by omega)) side.pos (by decide) hm

private theorem only_side {a b : Diagonal} {M N : List Cell} {rows : List Diagonal.Band}
    (pair : a.TwoSides b band.word T T 124 M N)
    (hm : 0 < m) (yes : Diagonal.accepts rows m i)
    (tests : (rows.all fun row => row.check b N plan 124 0 3) = true) :
    ∀ j z l n, Clash band.word (T+i) (124*m) (scale a.d m) j z l n → a.idle z := by
  let k := i/124
  let r := i%124
  obtain ⟨g,mem,x,y⟩ := cover r (by unfold r;omega)
  have eq : T+r+124*k = T+i := by unfold r k; rw [Nat.add_assoc,Nat.mod_add_div]
  have ok := (Diagonal.table_at (i:=i) (k:=k) pair.second.pos hm
    (by obtain ⟨row,h,inc,_⟩ := yes;exact ⟨row,h,inc⟩) tests mem
    (by omega) (by omega)).mpr yes
  intro j z l n bad
  rw [← eq] at bad
  exact pair.on_side (by omega) hm (hulls hit g mem r x y) ok bad

theorem northeast {row : Contact} (mem : row ∈ ne) (whereAt : row.Covers m i) :
    upper.AtCorner band.word (T+i) (124*m) row.cell row.phase ∧ row.phase ≠ 0 ∧
    ∀ j z l n, Clash band.word (T+i) (124*m) (scale (2,-2) m) j z l n ↔
      j = 0 ∧ n = 0 ∧ l ≠ 0 ∧ (orbit band.word T).symbols z = l ∧
      upper.idle z ∧ upper.Q z ∧ upper.X z ≤ upper.X row.cell ∧ upper.Y row.cell ≤ upper.Y z := by
  have pair := sides hit
  obtain ⟨corner,ink⟩ := locate hit pair.first rfl
    (List.all_eq_true.mp corners_checked.1 _ mem) whereAt
  obtain ⟨rfl,lo,hi⟩ := (coverage m i).1.mp ⟨row,mem,whereAt⟩
  have free : Diagonal.accepts southRows 1 i :=
    ⟨southRows[0],List.getElem_mem _,by simp [southRows,Diagonal.Band.Includes],by simp [southRows,Diagonal.Band.Free]⟩
  have side := only_side hit pair (by decide) free south_checked
  have next := (multiples hit (i+124*1) 1 (by decide)).mpr (by unfold Clear;omega)
  rw [← Nat.add_assoc] at next
  exact ⟨corner,ink,fun _ _ _ _ => pair.physical (by omega) (by omega)
    (by decide) next side corner.1⟩

theorem southwest {row : Contact} (mem : row ∈ sw) (whereAt : row.Covers m i) :
    lower.AtCorner band.word (T+i) (124*m) row.cell row.phase ∧ row.phase ≠ 0 ∧
    ∀ j z l n, Clash band.word (T+i) (124*m) (scale (2,-2) m) j z l n ↔
      j = 0 ∧ n = 0 ∧ l ≠ 0 ∧ (orbit band.word T).symbols z = l ∧
      lower.idle z ∧ lower.Q z ∧ lower.X z ≤ lower.X row.cell ∧ lower.Y row.cell ≤ lower.Y z := by
  have pair := (sides hit).swap
  obtain ⟨corner,ink⟩ := locate hit pair.first rfl
    (List.all_eq_true.mp corners_checked.2 _ mem) whereAt
  have limits := (coverage m i).2.mp ⟨row,mem,whereAt⟩
  have free : Diagonal.accepts northRows m i :=
    ⟨northRows[1],List.getElem_mem _,by simp [northRows,Diagonal.Band.Includes]; omega,
      by simp [northRows,Diagonal.Band.Free]; omega⟩
  have side := only_side hit pair (by omega) free north_checked
  have next := (multiples hit (i+124*m) m (by omega)).mpr (by unfold Clear;omega)
  rw [← Nat.add_assoc] at next
  exact ⟨corner,ink,fun _ _ _ _ => pair.physical (by omega) (by omega)
    (by omega) next side corner.1⟩

end AtlasFrontier.LastFailure.Switch
