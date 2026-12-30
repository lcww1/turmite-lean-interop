import Return92.Solver

/-! A conditional classification for unequal drift. In particular the
92 clear multipliers are 91 through 182 inclusive. No blank prefix
to the proposed entrance is claimed. -/
namespace AtlasFrontier.LastFailure.Return92
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxHeartbeats 16000000
attribute [local irreducible] orbit

def Pass (m S : Nat) := Good band.word S (668*m) (scale (-4,-2) m)

variable (hit : Arrival 32941419) (extra : Extra)
include hit extra

theorem all (S q : Nat) (v : Cell) :
    Good band.word S q v ↔ 32941419 ≤ S ∧ 0 < q ∧ 668 ∣ q ∧
      v = scale (-4,-2) (q/668) ∧ Diagonal.accepts bands (q/668) (S-32941419) := by
  rw [(solver hit extra).all]
  by_cases pos : 0 < q/668
  · rw [← (solver hit extra).correct _ pos]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => multiples hit extra _ _ pos
  have bad : ¬ (0 < q ∧ 668 ∣ q) := by
    rintro ⟨h,a,rfl⟩
    omega
  constructor <;> intro h <;> exact (bad ⟨h.2.1,h.2.2.1⟩).elim

private theorem per_band (m : Nat) (hm : 0 < m) (b : Diagonal.Band)
    (mem : b ∈ bands) (inc : b.Includes m) (i : Nat) :
    Pass m (32941419+i) ↔ b.Free i :=
  Diagonal.Band.sound (solver hit extra) hm inc (List.all_eq_true.mp checked b mem) i

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 32941419+4926 ≤ S := by
  constructor
  · intro allm
    have h := allm 188 (by decide)
    have le := ((all hit extra S _ _).mp h).1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [per_band hit extra 188 (by decide) bands[13] (List.getElem_mem _) (by unfold Diagonal.Band.Includes; decide)] at h
    have := h (0,4926) (by decide)
    omega
  intro late m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 32941419 ≤ S by omega)
  obtain ⟨b,mem,inc⟩ := cover m hm
  rw [per_band hit extra m hm b mem inc]
  have bound : (bands.all fun g => g.failed.all fun f => decide (f.2 ≤ 4926)) = true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at bound
  exact fun f hf => Or.inr (Nat.le_trans (bound b mem f hf) (by omega))

/-- Every loss of a successful rectangle and no other start. -/
theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 32941419 S ↔
      (m = 79 ∧ S = 32941419+2812) ∨ (m = 80 ∧ S = 32941419+2144) ∨
      (m = 81 ∧ (S = 32941419+808 ∨ S = 32941419+1476)) ∨
      (m = 82 ∧ S = 32941419+140) ∨ (m = 89 ∧ S = 32941419+3750) ∨
      (m = 90 ∧ S = 32941419+4148) ∨ (m = 183 ∧ S = 32941419+4418) ∨
      (m = 187 ∧ S = 32941419+4816) := by
  obtain ⟨b,mem,inc⟩ := cover m hm
  have transition (i : Nat) : Pass m (32941419+i) ↔ b.Free i :=
    per_band hit extra m hm b mem inc i
  have eq : Gap (Pass m) 32941419 S ↔
      32941419 < S ∧ b.Free (S-32941419-1) ∧ ¬ b.Free (S-32941419) := by
    constructor
    · rintro ⟨⟨i,rfl,h⟩,no,_⟩
      rw [Nat.add_assoc,transition] at no
      rw [transition] at h
      exact ⟨by omega,by rwa [show 32941419+i+1-32941419-1=i by omega],
        by rwa [show 32941419+i+1-32941419=i+1 by omega]⟩
    rintro ⟨lt,h,no⟩
    rw [← transition,show 32941419+(S-32941419)=S by omega] at no
    exact ⟨⟨_,by omega,(transition _).mpr h⟩,no,S+32941419+4926,by omega,
      (common hit extra _).mpr (by omega) _ hm⟩
  rw [eq]
  clear eq transition hit extra
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Diagonal.Band.Includes,Diagonal.Band.Free] at inc ⊢ <;> omega

theorem interrupted_iff (m : Nat) (hm : 0 < m) :
    (∃ S, Gap (Pass m) 32941419 S) ↔ m ∈ [79,80,81,82,89,90,183,187] := by
  simp only [gaps hit extra _ _ hm,exists_or]
  simp

theorem return92 :
    (∃ S, Gap (Pass 90) 32941419 S) ∧
    (∀ m, 91 ≤ m → m ≤ 182 → ¬ ∃ S, Gap (Pass m) 32941419 S) ∧
    (∃ S, Gap (Pass 183) 32941419 S) := by
  refine ⟨(interrupted_iff hit extra _ (by decide)).mpr (by decide),?_,
    (interrupted_iff hit extra _ (by decide)).mpr (by decide)⟩
  intro m lo hi
  rw [interrupted_iff hit extra _ (by omega)]
  simp
  omega

end AtlasFrontier.LastFailure.Return92
