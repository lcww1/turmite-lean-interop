import Switch48.Bands

namespace AtlasFrontier.SwitchGuard.Survey48
open TurmiteInterop TurmiteInterop.Itinerary.Corner FortyEight
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false

/- The low edge runs through a row of almost-full tiles. Check it
in short intervals so that a single kernel reduction stays small. -/
private def piece (i n : Nat) :=
  (List.range' i n).all fun x => southeast.fits true false thin at50331648.board x 5

private theorem low0 : piece 0 5 = true := by decide +kernel
private theorem low5 : piece 5 5 = true := by decide +kernel
private theorem low10 : piece 10 5 = true := by decide +kernel
private theorem low15 : piece 15 5 = true := by decide +kernel
private theorem low20 : piece 20 5 = true := by decide +kernel
private theorem low25 : piece 25 5 = true := by decide +kernel
private theorem low30 : piece 30 5 = true := by decide +kernel
private theorem low35 : piece 35 5 = true := by decide +kernel
private theorem low40 : piece 40 5 = true := by decide +kernel
private theorem low45 : piece 45 5 = true := by decide +kernel
private theorem low50 : piece 50 5 = true := by decide +kernel
private theorem low55 : piece 55 5 = true := by decide +kernel
private theorem low60 : piece 60 5 = true := by decide +kernel
private theorem low65 : piece 65 4 = true := by decide +kernel

private theorem edge :
    ((List.range 69).all fun x => southeast.fits true false thin at50331648.board x 5) = true := by
  have eq : List.range 69 =
      List.range' 0 5 ++
      List.range' 5 5 ++
      List.range' 10 5 ++
      List.range' 15 5 ++
      List.range' 20 5 ++
      List.range' 25 5 ++
      List.range' 30 5 ++
      List.range' 35 5 ++
      List.range' 40 5 ++
      List.range' 45 5 ++
      List.range' 50 5 ++
      List.range' 55 5 ++
      List.range' 60 5 ++
      List.range' 65 4 := by decide +kernel
  rw [eq]
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨low0,low5⟩,low10⟩,low15⟩,low20⟩,low25⟩,low30⟩,low35⟩,low40⟩,low45⟩,low50⟩,low55⟩,low60⟩,low65⟩

private theorem lo : band southeast true false 0 5 = true := by decide +kernel
private theorem hi : band southeast true false 6 6 = true := by decide +kernel

theorem b0 : band southeast true false 0 12 = true := by
  have eq : List.range' 0 12 = List.range' 0 5 ++ [5] ++ List.range' 6 6 := by decide +kernel
  unfold band
  rw [eq]
  simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨⟨lo,edge⟩,hi⟩

end AtlasFrontier.SwitchGuard.Survey48
