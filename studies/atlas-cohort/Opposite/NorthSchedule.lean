import Opposite.North
import GapTypes.Offset

/-! First success, interruptions and the first permanent common pass. -/
namespace AtlasFrontier.Short18.LLLLLRRRLLL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def waitFor (m : Nat) := if m ≤ 3 then 49 else if m = 4 then 185 else 321

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem schedule (m i : Nat) (hm : 0 < m) :
    Pass m (143356+i) ↔ waitFor m ≤ i ∧
      (m = 3 → i < 161 ∨ 185 ≤ i) ∧
      (m = 4 → i < 297 ∨ 321 ≤ i) := by
  rw [multiples _ _ hm]
  simp only [Diagonal.accepts,bands,some_cons,Diagonal.Band.Includes,
    Diagonal.Band.Free,List.forall_mem_cons]
  simp
  unfold waitFor
  repeat' first | split | omega

theorem exact_schedule (m S : Nat) (hm : 0 < m) :
    Pass m S ↔ 143356 + waitFor m ≤ S ∧
      (m = 3 → S < 143517 ∨ 143541 ≤ S) ∧
      (m = 4 → S < 143653 ∨ 143677 ≤ S) := by
  by_cases lo : 143356 ≤ S
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [schedule _ _ hm]
    omega
  constructor
  · intro yes
    exact (lo ((all _ _ _).mp yes).1).elim
  · intro early
    omega

theorem first (m : Nat) (hm : 0 < m) : Pass m (143356 + waitFor m) := by
  rw [schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem gaps (m S : Nat) (hm : 0 < m) :
    Gap (Pass m) 143356 S ↔ (m = 3 ∧ S = 143517) ∨ (m = 4 ∧ S = 143653) := by
  constructor
  · rintro ⟨⟨i,rfl,h⟩,no,_⟩
    rw [exact_schedule _ _ hm] at no h
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · refine ⟨⟨160,rfl,?_⟩,?_,143541,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]
  · refine ⟨⟨296,rfl,?_⟩,?_,143677,by decide,?_⟩ <;>
      rw [exact_schedule _ _ hm] <;> simp [waitFor]

theorem common (S : Nat) : (∀ m, 0 < m → Pass m S) ↔ 143677 ≤ S := by
  constructor
  · intro h
    have := ((exact_schedule 5 S (by decide)).mp (h 5 (by decide))).1
    exact this
  intro late m hm
  rw [exact_schedule _ _ hm]
  unfold waitFor
  repeat' first | split | omega

theorem stabilizes (n : Nat) :
    (∀ m, 0 < m → n ≤ m → ∀ S, Pass m S ↔ 143677 ≤ S) ↔ 5 ≤ n := by
  constructor
  · intro h
    by_cases small : n ≤ 4
    · have := (h 4 (by decide) small 143541).mp (first 4 (by decide))
      omega
    omega
  intro h m hm lo S
  rw [exact_schedule m S hm]
  unfold waitFor
  repeat' first | split | omega

theorem pass_next (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    Pass m (143356+i+136*m) := by
  rw [exact_schedule _ _ hm]
  unfold waitFor at late ⊢
  repeat' first | split at * | omega

open Diagonal (Contact)
open TurmiteInterop.Itinerary (scale)
def contacts : List Contact := [
  ⟨3,161,185,(-30, 14),1⟩,
  ⟨4,297,321,(-32, 18),1⟩]

theorem located {r : Contact} {m i : Nat} (mem : r ∈ contacts) (hit : r.Covers m i) :
    axis.AtCorner band.word (143356+i) (136*m) r.cell r.phase ∧ ¬ Pass m (143356+i) := by
  have ok : (contacts.all fun r =>
      r.check axis plan 136 3 (grid.read at143356.board)) = true := by decide +kernel
  obtain ⟨rfl,lo,hi⟩ := hit
  exact Contact.sound solver (Comparison.state_at seg143356).2.2
    (List.all_eq_true.mp ok _ mem) lo hi

theorem coverage (m i : Nat) (hm : 0 < m) (late : waitFor m ≤ i) :
    ¬ Pass m (143356+i) ↔ ∃ r ∈ contacts, r.Covers m i := by
  rw [schedule _ _ hm]
  simp [contacts,Contact.Covers]
  omega

private theorem local_test {r : Contact} (mem : r ∈ contacts) :
    r.phase ≠ 0 ∧ ∀ z ∈ marks, axis.X z ≤ axis.X r.cell →
      axis.Y r.cell ≤ axis.Y z → z = r.cell := by
  have ok : ∀ u ∈ contacts, u.phase ≠ 0 ∧ ∀ z ∈ marks, axis.X z ≤ axis.X u.cell →
      axis.Y u.cell ≤ axis.Y z → z = u.cell := by decide +kernel
  exact ok r mem

/-- All unequal ordered pairs of digits in every copy after the chosen
multiplier first passes. The cell z is measured on the original lattice. -/
theorem discrepancies (m i j : Nat) (z : Cell) (l r : Nat)
    (hm : 0 < m) (late : waitFor m ≤ i) :
    Clash band.word (143356+i) (136*m) (scale (-2,2) m) j z l r ↔
      j = 0 ∧ r = 0 ∧ ∃ row ∈ contacts, row.Covers m i ∧ z = row.cell ∧ l = row.phase := by
  have after : 143356+49 ≤ 143356+i := by
    unfold waitFor at late
    repeat' first | split at late | omega
  have next := pass_next m i hm late
  have start : 143356 ≤ 143356+i := by omega
  change Clash band.word (143356+i) (136*m) (scale axis.d m) j z l r ↔ _
  rw [solver.tail.clash_iff start after hm next]
  have only {row : Contact} (mem : row ∈ contacts) (hit : row.Covers m i) :
      axis.Blocker band.word (143356+i) 136 m j z ↔ j = 0 ∧ z = row.cell :=
    solver.tail.sole_corner solver.boundary start after hm next
      (located mem hit).1 (local_test mem).1 (local_test mem).2
  constructor
  · rintro ⟨b,rfl,rfl⟩
    have fail := (solver.tail.failure_iff solver.boundary start after hm).mpr ⟨j,z,b⟩
    obtain ⟨row,mem,hit⟩ := (coverage m i hm late).mp fail
    obtain ⟨rfl,rfl⟩ := (only mem hit).mp b
    exact ⟨rfl,rfl,row,mem,hit,rfl,(located mem hit).1.2.2⟩
  · rintro ⟨hj,hr,row,mem,hit,hz,hl⟩
    exact ⟨(only mem hit).mpr ⟨hj,hz⟩,by rw [hz,hl]; exact (located mem hit).1.2.2,hr⟩

end AtlasFrontier.Short18.LLLLLRRRLLL
