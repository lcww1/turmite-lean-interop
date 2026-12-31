import Switch16.Column
import Switch16.Southeast
import Switch16.Northeast
import Switch16.Northwest
import Switch16.Southwest

/-! Consequences of the next eight million moves, isolated from the
assembly. Switch16 supplies the interval, with no premise at the root. -/
namespace AtlasFrontier.SwitchGuard.Advance
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open Sixteenth Boundary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word Eighth.at8388608 at16777216 8388608
def remainder := walk word (SparseReplay.decode thin at16777216) 44810240
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Boundary.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Boundary.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 22 ∧
    (all.filter fun p => p.2 == 3).length = 21 ∧
    (all.filter fun p => p.2 != 3) = [((376,341),2)] := by decide +kernel

variable (progress : Run)
include progress

theorem prefix16 : walk word blank 16777216 = SparseReplay.decode thin at16777216 := by
  rw [show 16777216 = 8388608+8388608 by decide,← join,extended.1,progress.destination]

theorem guard : ∀ i, i < 16777216 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 8388608
  · exact extended.2 i lo
  have inner := (of_frame progress within).inside (i-8388608) (by omega)
  rw [← extended.1,pos,join,show 8388608+(i-8388608)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [state_only]
  unfold remainder startState
  rw [← prefix16 progress,← extended.1,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at16777216 s 44810240) (test : probe s = true) :
    Middle := thin_bridge (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 16777216) z ∧ rank (pos word blank) z 16777216 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (prefix16 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 16777216) z) ∧
      rank (pos word blank) z 16777216 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

theorem exception :
    Extreme true false (Reached word 16777216) (376,341) ∧
    rank (pos word blank) (376,341) 16777216 = 2 :=
  (complete progress true false _ _).mp (by decide +kernel)

end AtlasFrontier.SwitchGuard.Advance
