import Sweep48.Positions
import Sweep48.Edits50364416
import Sweep48.Edits52330496

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem startSE : Boundary.lower low true false (decode thin at50352143) = true :=
  by decide +kernel

private def strip (i n : Nat) :=
  (List.range' i n).all fun y =>
    (List.range 69).all fun x => (Boundary.marks low).fits true false thin at52330091.board x y

private theorem row0 : strip 0 4 = true := by decide +kernel

private def piece4 (i n : Nat) :=
  (List.range' i n).all fun x => (Boundary.marks low).fits true false thin at52330091.board x 4

private theorem col4_0 : piece4 0 6 = true := by decide +kernel
private theorem col4_6 : piece4 6 6 = true := by decide +kernel
private theorem col4_12 : piece4 12 6 = true := by decide +kernel
private theorem col4_18 : piece4 18 6 = true := by decide +kernel
private theorem col4_24 : piece4 24 6 = true := by decide +kernel
private theorem col4_30 : piece4 30 6 = true := by decide +kernel
private theorem col4_36 : piece4 36 6 = true := by decide +kernel
private theorem col4_42 : piece4 42 6 = true := by decide +kernel
private theorem col4_48 : piece4 48 6 = true := by decide +kernel
private theorem col4_54 : piece4 54 6 = true := by decide +kernel
private theorem col4_60 : piece4 60 6 = true := by decide +kernel
private theorem col4_66 : piece4 66 3 = true := by decide +kernel

private theorem row4 : strip 4 1 = true := by
  have eq : List.range 69 =
      List.range' 0 6 ++
      List.range' 6 6 ++
      List.range' 12 6 ++
      List.range' 18 6 ++
      List.range' 24 6 ++
      List.range' 30 6 ++
      List.range' 36 6 ++
      List.range' 42 6 ++
      List.range' 48 6 ++
      List.range' 54 6 ++
      List.range' 60 6 ++
      List.range' 66 3 := by decide +kernel
  change ([4].all fun y =>
    (List.range 69).all fun x => (Boundary.marks low).fits true false thin at52330091.board x y) = true
  rw [eq]
  simp only [List.all_cons,List.all_nil,Bool.and_true,List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨col4_0,col4_6⟩,col4_12⟩,col4_18⟩,col4_24⟩,col4_30⟩,col4_36⟩,col4_42⟩,col4_48⟩,col4_54⟩,col4_60⟩,col4_66⟩


private def piece5 (i n : Nat) :=
  (List.range' i n).all fun x => (Boundary.marks low).fits true false thin at52330091.board x 5

private theorem col5_0 : piece5 0 6 = true := by decide +kernel
private theorem col5_6 : piece5 6 6 = true := by decide +kernel
private theorem col5_12 : piece5 12 6 = true := by decide +kernel
private theorem col5_18 : piece5 18 6 = true := by decide +kernel
private theorem col5_24 : piece5 24 6 = true := by decide +kernel
private theorem col5_30 : piece5 30 6 = true := by decide +kernel
private theorem col5_36 : piece5 36 6 = true := by decide +kernel
private theorem col5_42 : piece5 42 6 = true := by decide +kernel
private theorem col5_48 : piece5 48 6 = true := by decide +kernel
private theorem col5_54 : piece5 54 6 = true := by decide +kernel
private theorem col5_60 : piece5 60 6 = true := by decide +kernel
private theorem col5_66 : piece5 66 3 = true := by decide +kernel

private theorem row5 : strip 5 1 = true := by
  have eq : List.range 69 =
      List.range' 0 6 ++
      List.range' 6 6 ++
      List.range' 12 6 ++
      List.range' 18 6 ++
      List.range' 24 6 ++
      List.range' 30 6 ++
      List.range' 36 6 ++
      List.range' 42 6 ++
      List.range' 48 6 ++
      List.range' 54 6 ++
      List.range' 60 6 ++
      List.range' 66 3 := by decide +kernel
  change ([5].all fun y =>
    (List.range 69).all fun x => (Boundary.marks low).fits true false thin at52330091.board x y) = true
  rw [eq]
  simp only [List.all_cons,List.all_nil,Bool.and_true,List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨col5_0,col5_6⟩,col5_12⟩,col5_18⟩,col5_24⟩,col5_30⟩,col5_36⟩,col5_42⟩,col5_48⟩,col5_54⟩,col5_60⟩,col5_66⟩

private theorem row6 : strip 6 6 = true := by decide +kernel
private theorem row12 : strip 12 12 = true := by decide +kernel
private theorem row24 : strip 24 12 = true := by decide +kernel
private theorem row36 : strip 36 12 = true := by decide +kernel
private theorem row48 : strip 48 12 = true := by decide +kernel
private theorem row60 : strip 60 12 = true := by decide +kernel
private theorem row72 : strip 72 4 = true := by decide +kernel

theorem endSE : Boundary.upper low true false thin at52330091 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  have eq : List.range 76 =
      List.range' 0 4 ++
      List.range' 4 1 ++
      List.range' 5 1 ++
      List.range' 6 6 ++
      List.range' 12 12 ++
      List.range' 24 12 ++
      List.range' 36 12 ++
      List.range' 48 12 ++
      List.range' 60 12 ++
      List.range' 72 4 := by decide +kernel
  change ((List.range 76).all fun y =>
    (List.range 69).all fun x => (Boundary.marks low).fits true false thin at52330091.board x y) = true
  rw [eq]
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨row0,row4⟩,row5⟩,row6⟩,row12⟩,row24⟩,row36⟩,row48⟩,row60⟩,row72⟩

end AtlasFrontier.SwitchGuard.Gap48
