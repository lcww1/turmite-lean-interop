import GapReturn60.Solver
import LastFailure.Gaps

/-! Exactly nine bounded interruptions, one for each extremal mark. -/
namespace AtlasFrontier.GapReturn60.LLLLLLRRLRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option Elab.async false
attribute [local irreducible] orbit

def Pass (m S : Nat) := Good band.word S (98*m) (scale (1,1) m)

/-- Absolute times, all candidate lags and all displacement vectors. -/
theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 560150 ≤ S ∧ 0 < q ∧ 98 ∣ q ∧ v = scale (1,1) (q/98) ∧
      Diagonal.accepts bands (q/98) (S-560150) := by
  rw [solver.all]
  by_cases pos : 0 < q/98
  · rw [← solver.correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples _ _ pos
  have bad : ¬ (0 < q ∧ 98 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

/-- The observation onset is the origin of these offsets. -/
def firstPass (m : Nat) : Nat :=
  if m ≤ 24 then 73 else if m ≤ 26 then 171 else if m ≤ 32 then 661
  else if m ≤ 60 then 759 else 955

/-- At period k, the west and north edges of the wide profile meet at
this physical cell. The coordinates are signed. -/
def corner (m k : Nat) : Cell := (57+(k:Int), (m:Int)+k-40)

theorem corner_iff (m k : Nat) :
    corner m k ∈ marks ↔ (m = 24 ∧ k = 1) ∨ (m = 26 ∧ 2 ≤ k ∧ k ≤ 6) ∨
      (m = 32 ∧ k = 7) ∨ (m = 60 ∧ 8 ≤ k ∧ k ≤ 9) := by
  simp [corner,marks]
  omega

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- An offset passes exactly when the wait is over and the wide profile
does not meet an extremal mark at its corner. -/
theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (560150+i) ↔ firstPass m ≤ i ∧
      ¬ (corner m (i/98) ∈ marks ∧ 31 ≤ i%98 ∧ i%98 < 73) := by
  rw [Pass,multiples _ _ hm,corner_iff]
  simp only [Diagonal.accepts,bands,some_cons,Diagonal.Band.Includes,
    Diagonal.Band.Free,List.forall_mem_cons]
  simp
  unfold firstPass
  repeat' first | split | omega

theorem start (m : Nat) (hm : 0 < m) (S : Nat) (h : Pass m S) :
    560150 + firstPass m ≤ S := by
  have le := (all S _ _).mp h |>.1
  have yes : Pass m (560150+(S-560150)) := by rwa [Nat.add_sub_of_le le]
  have := ((schedule _ _ hm).mp yes).1
  omega

theorem first (m : Nat) (hm : 0 < m) : Pass m (560150 + firstPass m) := by
  rw [schedule _ _ hm,corner_iff]
  unfold firstPass
  repeat' first | split | omega

/-- A certified gap begins exactly when a marked corner enters the
profile. This also excludes any extra interruption at the initial wait. -/
theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 560150 S ↔ ∃ k, corner m k ∈ marks ∧ S = 560150 + 98*k + 31 := by
  constructor
  · rintro ⟨⟨i,rfl,h⟩,bad,_⟩
    rw [Nat.add_assoc,schedule _ _ hm] at bad
    rw [schedule _ _ hm] at h
    refine ⟨(i+1)/98,?_⟩
    rw [corner_iff] at h bad ⊢
    omega
  rintro ⟨k,mem,rfl⟩
  rw [corner_iff] at mem
  refine ⟨⟨98*k+30,by omega,?_⟩,?_,560150+(98*k+73),by omega,?_⟩
  · rw [schedule _ _ hm,corner_iff]
    unfold firstPass
    repeat' first | split | omega
  · rw [Nat.add_assoc,schedule _ _ hm,corner_iff]
    omega
  · rw [schedule _ _ hm,corner_iff]
    unfold firstPass
    repeat' first | split | omega

theorem interrupted_iff (m : Nat) (hm : 0 < m) :
    (∃ S, Gap (Pass m) 560150 S) ↔ m = 24 ∨ m = 26 ∨ m = 32 ∨ m = 60 := by
  simp only [gaps _ _ hm,corner_iff]
  constructor
  · rintro ⟨_,_,h,_⟩
    omega
  intro h
  refine ⟨_,if m=24 then 1 else if m=26 then 2 else if m=32 then 7 else 8,?_,rfl⟩
  repeat' first | split | omega

end AtlasFrontier.GapReturn60.LLLLLLRRLRRR
