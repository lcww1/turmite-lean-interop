import Split168.Solver
import GapTypes.Patch

/-! Two interruptions of the same lag within its first successful cycle. -/
namespace AtlasFrontier.Short19.LRLLRRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open TurmiteInterop.Itinerary (scale)
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def waitFor (m : Nat) := if m ≤ 5 then 100 else 395

def Lost (i : Nat) := (177 ≤ i ∧ i < 233) ∨ (351 ≤ i ∧ i < 395)

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (192632+i) ↔ waitFor m ≤ i ∧ ¬ (m = 5 ∧ Lost i) := by
  rw [multiples _ _ hm]
  simp only [Diagonal.accepts,bands,some_cons,
    Diagonal.Band.Includes,Diagonal.Band.Free,List.forall_mem_cons]
  simp [waitFor,Lost]
  repeat' first | split | omega

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ 192632 + waitFor m ≤ S ∧
      (m = 5 → (S < 192809 ∨ 192865 ≤ S) ∧ (S < 192983 ∨ 193027 ≤ S)) := by
  by_cases lo : 192632 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    unfold Lost
    omega
  constructor
  · intro yes
    exact (lo ((all _ _ _).mp yes).1).elim
  · intro early
    omega

theorem first (m : Nat) (hm : 0 < m) : Pass m (192632+waitFor m) ∧
    ∀ S, Pass m S → 192632+waitFor m ≤ S := by
  refine ⟨?_,fun S h => ((exact_schedule _ _ hm).mp h).1⟩
  rw [schedule _ _ hm]
  simp [waitFor,Lost]
  split <;> omega

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 193027 ≤ S := by
  constructor
  · intro h
    exact ((exact_schedule 6 S (by decide)).mp (h 6 (by decide))).1
  intro late m hm
  rw [exact_schedule _ _ hm]
  unfold waitFor
  split <;> omega

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 192632 S ↔ m = 5 ∧ (S = 192809 ∨ S = 192983) := by
  constructor
  · rintro ⟨⟨i,rfl,h⟩,no,_⟩
    rw [exact_schedule _ _ hm] at no h
    omega
  rintro ⟨rfl,rfl|rfl⟩
  · refine ⟨⟨176,rfl,?_⟩,?_,192865,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]
  · refine ⟨⟨350,rfl,?_⟩,?_,193027,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]

theorem pass_next (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    Pass m (192632+i+168*m) := by
  rw [exact_schedule _ _ hm]
  omega

def contacts : List Contact := [
  ⟨5,177,183,(45,-26),1⟩,
  ⟨5,183,227,(45,-27),4⟩,
  ⟨5,227,233,(46,-27),2⟩,
  ⟨5,351,395,(47,-29),1⟩]

theorem located {r : Contact} {m i : Nat} (mem : r ∈ contacts) (hit : r.Covers m i) :
    axis.AtCorner band.word (192632+i) (168*m) r.cell r.phase ∧ ¬ Pass m (192632+i) := by
  have ok : (contacts.all fun r =>
      r.check axis plan 168 3 (grid.read at192632.board)) = true := by decide +kernel
  obtain ⟨rfl,lo,hi⟩ := hit
  exact Contact.sound solver (Comparison.state_at seg192632).2.2
    (List.all_eq_true.mp ok _ mem) lo hi

theorem coverage (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (192632+i) ↔ ∃ r ∈ contacts, r.Covers m i := by
  rw [schedule _ _ hm]
  simp [contacts,Contact.Covers,Lost]
  omega

end AtlasFrontier.Short19.LRLLRRL
