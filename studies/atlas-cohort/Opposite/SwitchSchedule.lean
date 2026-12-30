import Opposite.SwitchBoundary

/-! Every start, lag and displacement, conditional on Entrance. The two
stationary sides are tested separately before intersecting their passes. -/
namespace AtlasFrontier.LastFailure.Switch
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def northRows : List Diagonal.Band := [⟨1,1,[(0,0),(8,122)]⟩,⟨2,0,[(0,122)]⟩]
def southRows : List Diagonal.Band :=
  [⟨1,1,[(0,0)]⟩,⟨2,2,[(0,0)]⟩,⟨3,3,[(0,0)]⟩,⟨4,4,[(0,0),(273,357)]⟩,⟨5,5,[(0,0),(149,357)]⟩,⟨6,6,[(0,0),(25,357)]⟩,⟨7,0,[(0,357)]⟩]

def Clear (m i : Nat) :=
  (122 ≤ i ∨ m = 1 ∧ i < 8) ∧
  (m ≤ 3 ∨ m = 4 ∧ i < 273 ∨ m = 5 ∧ i < 149 ∨ 357 ≤ i)

theorem north_checked :
    (northRows.all fun row => row.check upper [(542,302)] plan 124 0 3) = true := by
  decide +kernel

theorem south_checked :
    (southRows.all fun row => row.check lower [(542,286)] plan 124 0 3) = true := by
  decide +kernel

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem both (m i : Nat) (hm : 0 < m) :
    Diagonal.accepts northRows m i ∧ Diagonal.accepts southRows m i ↔ Clear m i := by
  simp only [Diagonal.accepts,northRows,southRows,some_cons,Diagonal.Band.Includes,
    Diagonal.Band.Free,List.forall_mem_cons]
  simp [Clear]
  omega

theorem cover (r : Nat) (hr : r < 124) : ∃ g ∈ plan, g.lo ≤ r ∧ r < g.stop := by
  have ok : upper.profileCheck 124 broad path plan = true := by decide +kernel
  simp only [Diagonal.profileCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    List.any_eq_true,decide_eq_true_eq] at ok
  exact ok.2 r hr

variable {T : Nat} (hit : Entrance T)
include hit

theorem hulls (g : Profile) (mem : g ∈ plan) (r : Nat) (lo : g.lo ≤ r) (hi : r < g.stop) :
    Hull band.word (T+r) 124 g.box := by
  obtain ⟨walk,_,tr⟩ := evidence (local_entry hit)
  have ok : upper.profileCheck 124 broad path plan = true := by decide +kernel
  simp only [Diagonal.profileCheck,Bool.and_eq_true,List.all_eq_true] at ok
  exact ((Profile.sound (walk.twice tr) (ok.1 g mem)).2.2 r lo hi).1

theorem multiples (i m : Nat) (hm : 0 < m) :
    Good band.word (T+i) (124*m) (scale (2,-2) m) ↔ Clear m i := by
  let k := i/124
  let r := i%124
  obtain ⟨g,mem,left,right⟩ := cover r (by unfold r;omega)
  have div : r+124*k = i := Nat.mod_add_div _ _
  have eq : T+r+124*k = T+i := by omega
  have lt : i < k*124+g.stop := by omega
  have le : k*124+g.lo ≤ i := by omega
  have c := sides hit
  have up : ∃ b ∈ northRows, b.Includes m := by
    simp [northRows,Diagonal.Band.Includes]; omega
  have down : ∃ b ∈ southRows, b.Includes m := by
    simp [southRows,Diagonal.Band.Includes]; omega
  have table := c.passes_iff (k:=k) (by omega) hm (hulls hit g mem r left right)
  rw [eq,Diagonal.table_at c.first.pos hm up north_checked mem le lt,
    Diagonal.table_at c.second.pos hm down south_checked mem le lt,both m i hm] at table
  exact table

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ T ≤ S ∧ 0 < q ∧ 124 ∣ q ∧ v = scale (2,-2) (q/124) ∧
      Clear (q/124) (S-T) := by
  have phase := spectrum (local_entry hit)
  constructor
  · intro yes
    obtain ⟨lo,m,hm,rfl,rfl⟩ := (phase.lags yes.choose_spec.positive).mp yes.choose_spec.readings
    rw [Nat.mul_div_cancel_left _ phase.positive]
    exact ⟨lo,yes.choose_spec.positive,⟨m,rfl⟩,rfl,(multiples hit _ _ hm).mp
      (by rw [Nat.add_sub_of_le lo];exact yes)⟩
  rintro ⟨lo,pos,div,rfl,test⟩
  have eq := Nat.mul_div_cancel' div
  have hm : 0 < q/124 := by apply Nat.pos_of_mul_pos_left (a := 124);rwa [eq]
  have ok := (multiples hit _ _ hm).mpr test
  rwa [eq,Nat.add_sub_of_le lo] at ok


/-- At some lag, at all lags, or at a chosen lag are different questions.
The first interruption rules out every lag, the other two do not. -/
theorem any_lag (S : Nat) :
    (∃ q v, Good band.word S q v) ↔ T ≤ S ∧ (S < T+8 ∨ T+122 ≤ S) := by
  constructor
  · rintro ⟨q,v,h⟩
    have ⟨lo,_,_,_,ok⟩ := (all hit S q v).mp h
    unfold Clear at ok
    omega
  intro h
  refine ⟨124*1,scale (2,-2) 1,?_⟩
  have ok := (multiples hit (S-T) 1 (by decide)).mpr (by unfold Clear;omega)
  rwa [Nat.add_sub_of_le h.1] at ok

theorem common (S : Nat) :
    (∀ m, 0 < m → Good band.word S (124*m) (scale (2,-2) m)) ↔ T+357 ≤ S := by
  constructor
  · intro good
    have h := good 6 (by decide)
    have lo := ((all hit _ _ _).mp h).1
    have ok := (multiples hit (S-T) 6 (by decide)).mp (by rw [Nat.add_sub_of_le lo];exact h)
    unfold Clear at ok
    omega
  intro late m hm
  have ok := (multiples hit (S-T) m hm).mpr (by unfold Clear;omega)
  rwa [Nat.add_sub_of_le (show T ≤ S by omega)] at ok

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (fun s => Good band.word s (124*m) (scale (2,-2) m)) T S ↔
      (m = 1 ∧ S = T+8) ∨ (m = 4 ∧ S = T+273) ∨ (m = 5 ∧ S = T+149) := by
  dsimp only [Gap]
  constructor
  · rintro ⟨⟨i,rfl,yes⟩,no,_⟩
    rw [Nat.add_assoc,multiples hit _ _ hm] at no
    rw [multiples hit _ _ hm] at yes
    unfold Clear at no yes
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · refine ⟨⟨7,rfl,?_⟩,?_,T+122,by omega,?_⟩ <;> rw [multiples hit _ _ hm] <;> simp [Clear]
  · refine ⟨⟨272,rfl,?_⟩,?_,T+357,by omega,?_⟩ <;> rw [multiples hit _ _ hm] <;> simp [Clear]
  · refine ⟨⟨148,rfl,?_⟩,?_,T+357,by omega,?_⟩ <;> rw [multiples hit _ _ hm] <;> simp [Clear]

end AtlasFrontier.LastFailure.Switch
