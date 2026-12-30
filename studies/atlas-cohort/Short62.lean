import Short62.Pilot
import Short62.Batch2
import Short62.Batch3
import Short62.Batch4
import Short62.Batch5
import Short62.Batch6
import Short62.Batch7
import Short62.Batch8
import Short62.Other

/-! The 62 short blank-board proofs, including the pilot. Each record
carries its own path, visit-count and clock conclusions. -/
namespace AtlasFrontier.Short62
open LastFailure TurmiteLean.Highways
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def all : List Record :=
  block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8

theorem census : uniqueWords all ∧
    count all = ⟨62,136354,19880,885,918,39,16,31,29,2⟩ ∧
    (all.filter (fun r => r.c.obs + r.c.lag ≤ 1000)).length = 13 := by decide +kernel

theorem visits :
    (all.countP fun r => r.c.visits == 1) = 51 ∧
    (all.countP fun r => r.c.visits == 2) = 8 ∧
    (all.countP fun r => r.c.visits == 3) = 1 ∧
    (all.countP fun r => r.c.visits == 4) = 2 := by decide +kernel

theorem delays :
    (all.all fun r => decide (r.c.obs + r.c.lag ≤ 5000 ∧ r.c.delay ≤ 553 ∧
      r.c.obs ≤ r.c.pos+1+377 ∧ r.c.boxes ≤ r.c.cap)) = true ∧
    (all.countP fun r => r.c.delay == 553) = 1 ∧
    (all.countP fun r => r.c.obs == r.c.pos+1+377) = 1 ∧
    (all.map fun r => r.c.delay).sum = 4832 := by decide +kernel

theorem obstruction :
    (all.countP fun r => r.contains) = 33 ∧
    all.countP extra = 13 ∧
    (all.countP fun r => r.component < 0) = 7 ∧
    (all.all fun r => r.contains || r.c.boxes + 1 == r.c.cap) = true ∧
    (all.all fun r => r.c.cap ≤ r.c.boxes + 1) = true ∧
    (all.all fun r => !atCap r || r.contains) = true := by decide +kernel

/-- Each of the 13 remaining delayed cases has a second obstructing cell. -/
theorem separate (r : Record) (mem : r ∈ all.filter extra) :
    ∃ y, y ≠ r.prev ∧ Rectangle.Sweep r.box r.c.drift y ∧
      (orbit r.c.word (r.c.obs+r.c.lag)).symbols
        (TurmiteLean.Highways.Frontier.shift r.c.drift 1 y) ≠ (orbit r.c.word r.c.obs).symbols y := by
  have h := (List.mem_filter.mp mem).2
  simp [extra,immediate] at h
  exact r.other_conflict h.1 (by omega)

theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRLRLRLLLRL.band.word s q v) ↔ 2509 ≤ s :=
  LLRRRLRLRLRLLLRL.proved.any_rectangle s

theorem two_long :
    (all.filter beyond |>.map fun r => r.c.spelling) =
      ["LLLLLRLLLRRLLRRL","LLRRRLLLLLRLR"] := by decide +kernel

end AtlasFrontier.Short62
