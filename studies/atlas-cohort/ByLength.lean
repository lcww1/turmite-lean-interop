import ByLength.Diagonal
import ByLength.West

/-! Blank walks with length-filtered comparisons. The count tests and the
stronger forced-site tests use different groups of endpoint readings. -/
namespace AtlasFrontier.ByLength
open Short16 (Entry unique count)
open Short2000.Triple Short1600.Spatial
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

def rows : List Entry := [LLLRRRLLRRRLRLRR.entry, LRLRLRRLLRLLLRRR.entry]

theorem roster :
    unique rows ∧ count rows = ⟨2,11056697,23060,184,186,1,0,1,0,0⟩ ∧
    (rows.map fun r => (r.c.pos, r.c.pos+1, r.c.obs, r.c.atBox)) =
      [(5359046,5359047,5359050,5359133), (5674586,5674587,5674587,5674595)] ∧
    (rows.map fun r => r.c.spelling) =
      [LLLRRRLLRRRLRLRR.Length.trial.rule, LRLRLRRLLRLLLRRR.Length.trial.rule] := by
  decide +kernel

/-- All starts at or after the first passing rectangle admit a passing lag. -/
theorem passes {r : Entry} (mem : r ∈ rows) (S : Nat) :
    (∃ q v, Good r.c.word S q v) ↔ r.c.atBox ≤ S := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact LLLRRRLLRRRLRLRR.evidence.1.any_rectangle S
  · exact LRLRLRRLLRLLLRRR.evidence.1.any_rectangle S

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
    rw [show direction LLLRRRLLRRRLRLRR.entry.c.drift = (1,-1) by decide +kernel,
        show span LLLRRRLLRRRLRLRR.entry.c.drift = 42 by decide +kernel]
    exact ⟨by decide +kernel, rfl, ordered (plan LLLRRRLLRRRLRLRR.entry) rfl,
      LLLRRRLLRRRLRLRR.levels⟩
  · dsimp only
    rw [show direction LRLRLRRLLRLLLRRR.entry.c.drift = (-1,0) by decide +kernel,
        show span LRLRLRRLLRLLLRRR.entry.c.drift = 8 by decide +kernel]
    exact ⟨by decide +kernel, rfl, ordered (plan LRLRLRRLLRLLLRRR.entry) rfl,
      LRLRLRRLLRLLLRRR.levels⟩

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

end AtlasFrontier.ByLength
