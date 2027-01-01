import Short4000.RegionLLRLRLLLRLRLRRRR
import GapTypes.Single

/-! A single failed start at lag 228 coexists with two thirty-start
interruptions at longer lags. The same thirty offsets within a period
return one cycle later, with twice the multiplier and a new marked cell. -/
namespace AtlasFrontier.Short4000.LLRLRLLLRLRLRRRR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open Diagonal (Contact)
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

def waitFor (m : Nat) := if m ≤ 4 then 1 else if m ≤ 8 then 223 else 451

def contacts : List Contact := [
  ⟨4,193,223,(76,71),1⟩,
  ⟨8,421,451,(78,81),2⟩]

theorem timing (i m : Nat) (hm : 0 < m) :
    Pass m (3852098+i) ↔
      waitFor m ≤ i ∧ ¬ ∃ row ∈ contacts, row.Covers m i := by
  rw [schedule _ _ hm,← cutoff _ _ hm]
  simp [Diagonal.accepts,bands,Diagonal.Band.Includes,Diagonal.Band.Free,or_imp,forall_and,
    contacts,Contact.Covers]
  unfold waitFor
  grind only

theorem first (m : Nat) (hm : 0 < m) :
    Pass m (3852098+waitFor m) ∧ ∀ S, Pass m S → 3852098+waitFor m ≤ S := by
  constructor
  · rw [timing _ _ hm]
    simp [contacts,Contact.Covers]
    unfold waitFor
    grind only
  · intro S success
    have lo : 3852099 ≤ S := (proved.any_rectangle S).mp ⟨_,_,success⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3852098 ≤ S by omega)
    exact Nat.add_le_add_left ((timing _ _ hm).mp success).1 _

theorem located {r : Contact} {m i : Nat} (mem : r ∈ contacts) (hit : r.Covers m i) :
    axis.AtCorner band.word (3852098+i) (228*m) r.cell r.phase ∧ ¬ Pass m (3852098+i) := by
  have ok : (contacts.all fun r =>
      r.check axis plan 228 2 (grid.read at3852098.board)) = true := by decide +kernel
  obtain ⟨rfl,lo,hi⟩ := hit
  exact Contact.sound solver (Comparison.state_at seg3852098).2.2
    (List.all_eq_true.mp ok _ mem) lo hi

private theorem local_test {r : Contact} (mem : r ∈ contacts) :
    r.phase ≠ 0 ∧ ∀ z ∈ marks, axis.X z ≤ axis.X r.cell →
      axis.Y r.cell ≤ axis.Y z → z = r.cell := by
  have ok : ∀ u ∈ contacts, u.phase ≠ 0 ∧ ∀ z ∈ marks, axis.X z ≤ axis.X u.cell →
      axis.Y u.cell ≤ axis.Y z → z = u.cell := by decide +kernel
  exact ok r mem

/-- All literal field discrepancies at or after first success for a
given lag, over all translated copies and all physical cells. -/
theorem discrepancies (m i j : Nat) (z : Cell) (l r : Nat)
    (hm : 0 < m) (late : waitFor m ≤ i) :
    Clash band.word (3852098+i) (228*m) (scale (2,2) m) j z l r ↔
      j = 0 ∧ r = 0 ∧ ∃ row ∈ contacts, row.Covers m i ∧ z = row.cell ∧ l = row.phase := by
  have after : 3852098+1 ≤ 3852098+i := by unfold waitFor at late; grind only
  have next : Pass m (3852098+i+228*m) := by
    rw [Nat.add_assoc,timing _ _ hm]
    refine ⟨by omega,?_⟩
    simp [contacts,Contact.Covers]
    omega
  have start : 3852098 ≤ 3852098+i := by omega
  change Clash band.word (3852098+i) (228*m) (scale axis.d m) j z l r ↔ _
  rw [solver.tail.clash_iff start after hm next]
  have only {row : Contact} (mem : row ∈ contacts) (hit : row.Covers m i) :
      axis.Blocker band.word (3852098+i) 228 m j z ↔ j = 0 ∧ z = row.cell :=
    solver.tail.sole_corner solver.boundary start after hm next
      (located mem hit).1 (local_test mem).1 (local_test mem).2
  constructor
  · rintro ⟨b,rfl,rfl⟩
    have fail := (solver.tail.failure_iff solver.boundary start after hm).mpr ⟨j,z,b⟩
    have blocked : ∃ row ∈ contacts, row.Covers m i :=
      Classical.byContradiction fun no => fail ((timing _ _ hm).mpr ⟨late,no⟩)
    obtain ⟨row,mem,hit⟩ := blocked
    obtain ⟨rfl,rfl⟩ := (only mem hit).mp b
    exact ⟨rfl,rfl,row,mem,hit,rfl,(located mem hit).1.2.2⟩
  · rintro ⟨hj,hr,row,mem,hit,hz,hl⟩
    exact ⟨(only mem hit).mpr ⟨hj,hz⟩,by rw [hz,hl]; exact (located mem hit).1.2.2,hr⟩

/-- The second witness moves two columns and ten rows. In particular
the change of witness does not follow the drift of (2,2). -/
theorem doubled {i : Nat} (lo : 193 ≤ i) (hi : i < 223) :
    axis.AtCorner band.word (3852098+i) 912 (76,71) 1 ∧
    axis.AtCorner band.word (3852098+(i+228)) 1824 (78,81) 2 ∧
    ¬ Pass 4 (3852098+i) ∧ Pass 4 (3852098+(i+228)) ∧
    ¬ Pass 8 (3852098+i) ∧ Pass 8 (3852098+223) ∧
    ¬ Pass 8 (3852098+(i+228)) ∧ Pass 8 (3852098+451) ∧
    shift (2,2) 1 (76,71) ≠ (78,81) := by
  have a := located (r:=⟨4,193,223,(76,71),1⟩) (m:=4) (i:=i)
    (by simp [contacts]) ⟨rfl,lo,hi⟩
  have b := located (r:=⟨8,421,451,(78,81),2⟩) (m:=8) (i:=i+228)
    (by simp [contacts]) ⟨rfl,by change 421 ≤ _; omega,by change _ < 451; omega⟩
  refine ⟨a.1,b.1,a.2,?_,?_,(first 8 (by decide)).1,b.2,
    (schedule 451 8 (by decide)).mpr (by decide),by decide⟩
  · rw [timing _ _ (by decide)]
    simp [contacts,Contact.Covers,waitFor]
  · intro early
    have := ((timing _ _ (by decide)).mp early).1
    change 223 ≤ i at this
    omega

end AtlasFrontier.Short4000.LLRLRLLLRLRLRRRR
