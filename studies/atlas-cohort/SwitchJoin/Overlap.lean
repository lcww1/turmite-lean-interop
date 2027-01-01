import SwitchJoin.Law

/-! Exactly when two different lags are interrupted at the same start.
In that case both southwest marks are present at once. -/
namespace AtlasFrontier.SwitchGuard.SwitchRecord
open TurmiteLean LastFailure LastFailure.Switch
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option Elab.async false

variable {T : Nat} (hit : Entrance T)
include hit

theorem overlap (S q r : Nat) (u v : Cell) :
    q < r ∧ Interrupted band.word S q u ∧ Interrupted band.word S r v ↔
    T+273 ≤ S ∧ S < T+357 ∧ q = 496 ∧ r = 620 ∧ u = (8,-8) ∧ v = (10,-10) := by
  rw [interrupted hit,interrupted hit]
  unfold NE SW
  constructor
  · rintro ⟨lt,⟨_,a⟩,_,b⟩
    rcases a with ⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩ <;>
      rcases b with ⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩ <;> first | omega | exact ⟨by omega,by omega,by omega,by omega,rfl,rfl⟩
  · rintro ⟨lo,hi,rfl,rfl,rfl,rfl⟩
    exact ⟨by decide,⟨by omega,.inr (.inl ⟨rfl,rfl,by omega,by omega⟩)⟩,
      by omega,.inr (.inr ⟨rfl,rfl,by omega,by omega⟩)⟩

def contact (i : Nat) : Cell × Nat × Nat :=
  if i < 339 then ((541,286),3,4) else
  if i < 355 then ((541,285),7,4) else ((542,285),3,1)

theorem parallel (i : Nat) (lo : 273 ≤ i) (hi : i < 357) :
    let (z,a,b) := contact i
    lower.AtCorner band.word (T+i) 496 z a ∧
    lower.AtCorner band.word (T+i) 620 (z.1,z.2-2) b ∧
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  by_cases a : i < 339
  · simp only [contact,ite_eq_left a]
    exact ⟨(southwest hit (m:=4) (i:=i) (row:=sw[0]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,
      (southwest hit (m:=5) (i:=i) (row:=sw[7]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,
      by decide,by decide,by decide⟩
  by_cases b : i < 355
  · simp only [contact,ite_eq_right a,ite_eq_left b]
    exact ⟨(southwest hit (m:=4) (i:=i) (row:=sw[1]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,
      (southwest hit (m:=5) (i:=i) (row:=sw[8]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,by decide,by decide,by decide⟩
  · simp only [contact,ite_eq_right a,ite_eq_right b]
    exact ⟨(southwest hit (m:=4) (i:=i) (row:=sw[2]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,
      (southwest hit (m:=5) (i:=i) (row:=sw[9]) (List.getElem_mem _)
      (by simp [sw,Diagonal.Contact.Covers]; omega)).1,by decide,by decide,by decide⟩

end AtlasFrontier.SwitchGuard.SwitchRecord
