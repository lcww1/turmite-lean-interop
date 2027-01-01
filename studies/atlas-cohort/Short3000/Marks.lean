import GapBlank.Boundary

/-! Multiplier bands for the 224-period path. The proposed cuts are
checked against the replay and hulls in Short3000.Exceptional. -/
namespace AtlasFrontier.Short3000.LLRLRRLRLLLRR
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def axis : Diagonal := ⟨true,true,2,-63,101,-155,false,0,0⟩
def marks : List Cell :=
  [(-16,103),(-14,105),(-8,109),(-7,110),(8,111),(9,116),(10,117),(11,118),(13,120)]

def bands : List Diagonal.Band :=
  [⟨1,1,[(0,252)]⟩,⟨2,18,[(0,252)]⟩,
   ⟨19,19,[(0,252),(315,535),(539,759),(1285,1289)]⟩,
   ⟨20,20,[(0,759),(987,1289)]⟩,
   ⟨21,21,[(0,759),(763,1289)]⟩,
   ⟨22,23,[(0,1289)]⟩,
   ⟨24,24,[(0,1289),(1957,1961),(2181,2185),(2405,2409)]⟩,
   ⟨25,25,[(0,1289),(1733,2409)]⟩,
   ⟨26,26,[(0,1289),(1509,2409)]⟩,
   ⟨27,0,[(0,2409)]⟩]

theorem covered {m : Nat} (hm : 0 < m) : ∃ b ∈ bands, b.Includes m := by
  simp [bands,Diagonal.Band.Includes]
  omega

/-- Greatest successful multiplier before the final threshold.
Zero indicates that no positive multiplier succeeds. -/
def ceiling (i : Nat) :=
  if i < 252 then 0 else if i < 315 then 19 else
  if i < 535 then 18 else if i < 539 then 19 else
  if i < 759 then 18 else if i < 763 then 21 else
  if i < 987 then 20 else if i < 1285 then 19 else
  if i < 1289 then 18 else if i < 1509 then 26 else
  if i < 1733 then 25 else if i < 1957 then 24 else
  if i < 1961 then 23 else if i < 2181 then 24 else
  if i < 2185 then 23 else if i < 2405 then 24 else 23

theorem cutoff (i m : Nat) (hm : 0 < m) :
    Diagonal.accepts bands m i ↔ 2409 ≤ i ∨ m ≤ ceiling i := by
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  unfold ceiling
  grind only

theorem bounded (i : Nat) : ceiling i < 27 := by
  unfold ceiling
  grind only

theorem three_nineteen (i : Nat) :
    2409 ≤ i ∨ 19 ≤ ceiling i ↔
      252 ≤ i ∧ i < 315 ∨ 535 ≤ i ∧ i < 539 ∨ 759 ≤ i ∧ i < 1285 ∨ 1289 ≤ i := by
  rw [← cutoff i 19 (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

theorem three_twenty_four (i : Nat) :
    2409 ≤ i ∨ 24 ≤ ceiling i ↔
      1289 ≤ i ∧ i < 1957 ∨ 1961 ≤ i ∧ i < 2181 ∨ 2185 ≤ i ∧ i < 2405 ∨ 2409 ≤ i := by
  rw [← cutoff i 24 (by decide)]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and]
  omega

end AtlasFrontier.Short3000.LLRLRRLRLLLRR
