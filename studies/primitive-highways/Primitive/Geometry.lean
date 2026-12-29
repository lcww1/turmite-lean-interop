module

public import PowerTransfer.Infinite
public import TurmiteInterop.Itinerary

/-! Primitive LLR on the empty grid. The geometric input is the published
TurmiteLean prefix certificate projected onto three phases. -/
@[expose] public section
set_option autoImplicit false
namespace Primitive.LLR
open TurmiteInterop TurmiteInterop.Itinerary
open PowerTransfer (word state)
open PowerTransfer.Eighteen (root)

def ant : Word := word root
abbrev X := pos ant blank
def drift (d : Nat) : Cell := (-(d : Int), -(d : Int))
def site (q : Nat) : Cell := (-1 - (q : Int), -2 - (q : Int))

/-- No nonidentity rotation of LLR agrees on the entire alphabet. -/
theorem primitive : ∀ i : Fin 3, (∀ j : Fin 3,
    letter ant ((i.val+j.val)%3) = letter ant j.val) → i.val = 0 := by decide

theorem path_cut (A : Nat) : Translates ant blank A 18 (-1,-1) ↔ 38 ≤ A := by
  unfold Translates
  rw [show pos ant blank = _ from PowerTransfer.position root TurmiteLean.Highways.blank]
  exact PowerTransfer.Eighteen.exact_path_onset (k := 1) (hk := by decide)
    (TurmiteLean.Highways.Memory.valid_blank _) ⟨rfl,rfl,fun _ => rfl⟩ A

theorem positions (p : Nat) (v : Cell) :
    (∃ A, Translates ant blank A p v) ↔ ∃ d, p = 18*d ∧ v = drift d := by
  unfold Translates
  rw [show pos ant blank = _ from PowerTransfer.position root TurmiteLean.Highways.blank]
  exact PowerTransfer.Eighteen.position_spectrum (k := 1) (hk := by decide)
    (TurmiteLean.Highways.Memory.valid_blank _) ⟨rfl,rfl,fun _ => rfl⟩ p v

theorem blocks (t q : Nat) (ht : 38 ≤ t) : X (t+18*q) = shift (drift q) (X t) := by
  induction q with
  | zero => simp [drift,shift]
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, show X (t+18*q+18) = shift (-1,-1) (X (t+18*q)) from (path_cut 38).mpr (by decide) _ (by omega), ih]
    apply Prod.ext <;> simp [drift,shift] <;> omega

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem early (j : Fin 55) :
    let t := j.val
    let u := ([4,5,6,7,0,1,2,3,0,13,14,15,0,9,10,11,0,9,22,23,24,9,18,19,20,9,18,3,
      0,9,18,19,36,37,38,19,32,33,34,19,32,45,46,47,32,41,42,43,32,41,18,3,68,41,18] : List Nat)[t]?.getD 0
    (0 ≤ (X t).1 ∨ (X t).1 - (X t).2 ≠ 1) ∧ u ≠ t ∧ X u = X t := by
  revert j; decide +kernel

private theorem block (j : Fin 18) :
    let t := 55+j.val
    let u := ([39,40,41,42,63,64,65,42,59,60,61,42,59,52,0,86,59,52] : List Nat)[j.val]?.getD 0
    if t = 69 then X t = (-1,-2)
    else (X t).1 - (X t).2 ≠ 1 ∧ 38 ≤ u ∧ u ≠ t ∧ X u = X t := by
  revert j; decide +kernel

theorem site_inj {a b : Nat} (h : site a = site b) : a = b := by
  have := congrArg Prod.fst h
  simp only [site] at this
  omega

theorem hit (q : Nat) : X (69+18*q) = site q := by
  rw [blocks _ _ (by decide), show X 69 = (-1,-2) by decide +kernel]
  simp [shift,drift,site,Int.sub_eq_add_neg]

/-- Either a specified single visit or a certified second visit. -/
theorem visits (t : Nat) :
    (∃ q, t = 69+18*q) ∨
    ((∀ q, X t ≠ site q) ∧ ∃ u, u ≠ t ∧ X u = X t) := by
  by_cases h : t < 55
  · obtain ⟨b,ne,e⟩ := early ⟨t,h⟩
    right
    refine ⟨?_,_,ne,e⟩
    intro q eq
    change 0 ≤ (X t).1 ∨ (X t).1 - (X t).2 ≠ 1 at b
    rw [eq] at b
    simp only [site] at b
    omega
  obtain ⟨j,n,hj,rfl⟩ : ∃ j n : Nat, j < 18 ∧ t = 55+j+18*n :=
    ⟨(t-55)%18,(t-55)/18,by omega,by omega⟩
  by_cases e : 55+j = 69
  · exact .inl ⟨n,by omega⟩
  have b := block ⟨j,hj⟩
  simp only [e, ite_false] at b
  obtain ⟨off,hu,ne,eq⟩ := b
  right
  constructor
  · intro q he
    rw [blocks _ _ (by omega)] at he
    have x := congrArg Prod.fst he
    have y := congrArg Prod.snd he
    simp only [drift,shift,site] at x y
    omega
  · exact ⟨_+18*n, fun h => ne (Nat.add_right_cancel h), by
      rw [blocks _ _ hu, blocks _ _ (by omega), eq]⟩

theorem unique (q t : Nat) : X t = site q ↔ t = 69+18*q := by
  constructor
  · intro h
    rcases visits t with ⟨i,rfl⟩ | ⟨no,_⟩
    · rw [hit] at h; rw [site_inj h]
    · exact absurd h (no q)
  · rintro rfl; exact hit q

end Primitive.LLR
