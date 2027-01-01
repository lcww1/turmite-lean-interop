import GapBlank.Boundary

/-! Multiplier bands for the 232-period path. The proposed cuts are
checked against the replay and hulls in Short3500.Exceptional. -/
namespace AtlasFrontier.Short3500.LLRLRRLLLRLRR
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def axis : Diagonal := ⟨false,false,2,-73,113,-175,true,0,0⟩
def marks : List Cell := [(-113,10),(-117,8),(-119,6),(-120,1),(-121,0)]

-- [0,0) records the empty initial wait at multipliers through 25.
def bands : List Diagonal.Band :=
  [⟨1,1,[(0,0)]⟩,⟨2,23,[(0,0)]⟩,
   ⟨24,24,[(0,0),(524,566),(756,798)]⟩,
   ⟨25,25,[(0,0),(60,102),(292,798)]⟩,
   ⟨26,26,[(0,798),(862,928),(988,1030)]⟩,
   ⟨27,0,[(0,1030)]⟩]

theorem covered {m : Nat} (hm : 0 < m) : ∃ b ∈ bands, b.Includes m := by
  simp [bands,Diagonal.Band.Includes]
  omega

/-- Greatest successful multiplier before the final threshold. -/
def ceiling (i : Nat) :=
  if i < 60 then 25 else if i < 102 then 24 else
  if i < 292 then 25 else if i < 524 then 24 else
  if i < 566 then 23 else if i < 756 then 24 else
  if i < 798 then 23 else if i < 862 then 26 else
  if i < 928 then 25 else if i < 988 then 26 else 25

theorem cutoff (i m : Nat) (hm : 0 < m) :
    Diagonal.accepts bands m i ↔ 1030 ≤ i ∨ m ≤ ceiling i := by
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  unfold ceiling
  grind only

theorem bounded (i : Nat) : ceiling i < 27 := by
  unfold ceiling
  grind only

theorem lower (i : Nat) : 23 ≤ ceiling i := by
  unfold ceiling
  grind only

end AtlasFrontier.Short3500.LLRLRRLLLRLRR
