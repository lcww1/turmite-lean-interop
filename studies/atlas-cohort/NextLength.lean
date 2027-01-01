import NextLength.South
import NextLength.West

/-! Blank walks with length-filtered comparisons. The count tests and the
stronger forced-site tests use different groups of endpoint readings. -/
namespace AtlasFrontier.NextLength
open Short16 (Entry unique count)
open Short2000.Triple Short1600.Spatial
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

def rows : List Entry := [LLRRLRRRLRLLL.entry, LRLRLRRRRLLRLRL.entry]

theorem roster :
    unique rows ∧ count rows = ⟨2,15276305,3800,42,42,2,0,2,2,0⟩ ∧
    (rows.map fun r => (r.c.pos, r.c.pos+1, r.c.obs, r.c.atBox)) =
      [(6808535,6808536,6808537,6808546), (8463966,8463967,8463968,8464355)] ∧
    (rows.map fun r => r.c.spelling) =
      [LLRRLRRRLRLLL.Length.trial.rule, LRLRLRRRRLLRLRL.Length.trial.rule] := by
  decide +kernel

/-- All starts at or after the first passing rectangle admit a passing lag. -/
theorem passes {r : Entry} (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact LLRRLRRRLRLLL.evidence.1.any_rectangle S
  · exact LRLRLRRRRLLRLRL.evidence.1.any_rectangle S

/-- For both walks all four spatial periods coincide. -/
theorem spatial {r : Entry} (mem : r ∈ rows) :
    let v := r.c.drift
    let d := span v
    let g := direction v
    Nat.gcd g.1.natAbs g.2.natAbs = 1 ∧ scale g d = v ∧
    (∀ n, 0 < n → (Ordered (ant r.c.band) g n ↔ d ∣ n)) ∧
    Levels (plan r) g d d d := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · dsimp only
    rw [show direction LLRRLRRRLRLLL.entry.c.drift = (0,-1) by decide +kernel,
        show span LLRRLRRRLRLLL.entry.c.drift = 12 by decide +kernel]
    exact ⟨by decide +kernel, rfl, ordered (plan LLRRLRRRLRLLL.entry) rfl,
      LLRRLRRRLRLLL.levels⟩
  · dsimp only
    rw [show direction LRLRLRRRRLLRLRL.entry.c.drift = (-1,0) by decide +kernel,
        show span LRLRLRRRRLLRLRL.entry.c.drift = 8 by decide +kernel]
    exact ⟨by decide +kernel, rfl, ordered (plan LRLRLRRRRLLRLRL.entry) rfl,
      LRLRLRRRRLLRLRL.levels⟩

theorem exact_levels {r : Entry} {a b c : Nat} (mem : r ∈ rows)
    (h : Levels (plan r) (direction r.c.drift) a b c) :
    a = span r.c.drift ∧ b = a ∧ c = b := by
  have all := (spatial mem).2.2.2
  have same {x y : Nat} (law : ∀ n, x ∣ n ↔ y ∣ n) : x = y :=
    Nat.dvd_antisymm ((law y).mpr (Nat.dvd_refl _)) ((law x).mp (Nat.dvd_refl _))
  have left := same (fun n => (h.counts n).symm.trans (all.counts n))
  have mid := same (fun n => (h.phases n).symm.trans (all.phases n))
  have right := same (fun n => (h.sites n).symm.trans (all.sites n))
  exact ⟨left, mid.trans left.symm, right.trans mid.symm⟩

end AtlasFrontier.NextLength
