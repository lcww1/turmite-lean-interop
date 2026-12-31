import Sweep40
import Switch48.Southeast
import Switch48.Northeast
import Switch48.Northwest
import Switch48.Southwest

/-! Exact enumerations at 48 × 2^20, given the verified incoming segment.
The main module supplies the segment and removes the hypothesis. -/
namespace AtlasFrontier.SwitchGuard.Step48
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.GuardedReplay
open TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open FortyEight Survey48
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
attribute [local irreducible] walk

abbrev Run := Segment thin word LastWest.at44072756 at50331648 6258892
def remainder := walk word (SparseReplay.decode thin at50331648) 11255808
def frontier : Bool → Bool → Marks
  | true, true => northeast
  | true, false => Survey48.southeast
  | false, true => northwest
  | false, false => southwest

def all := northeast ++ Survey48.southeast ++ northwest ++ southwest

theorem totals : (all.map Prod.fst).Nodup ∧ all.length = 31 ∧
    (all.all fun p => p.2 == 3) = true := by decide +kernel

def moveMarks (v : Cell) (ms : Marks) : Marks := ms.map fun (z,k) => (shift v z,k)

/-- The 31 previous records move in diagonal groups. These are
identities of lists, with no assumption of periodicity. -/
theorem translated :
    northeast = moveMarks (15,15) (Survey40.northeast.take 3) ++
      moveMarks (14,14) (Survey40.northeast.drop 3) ∧
    southwest = moveMarks (-12,-12) Survey40.southwest ∧
    northwest = moveMarks (-12,12) (Survey40.northwest.take 6) ++
      moveMarks (-14,14) (Survey40.northwest.drop 6) ∧
    Survey48.southeast = moveMarks (15,-15) (Survey40.southeast.take 11) ++
      moveMarks (12,-12) (Survey40.southeast.drop 11) := by decide +kernel

variable (progress : Run)
include progress

theorem at48 : walk word blank 50331648 = SparseReplay.decode thin at50331648 := by
  rw [show 50331648 = 44072756+6258892 by decide,← join,
    Loss40.finish]
  exact progress.destination

theorem safe : ∀ i, i < 50331648 → permit (pos word blank i) = true := by
  intro i hi
  by_cases lo : i < 41943040
  · exact Switch40.checkpoint.2 i lo
  have inner := (of_frame (Loss40.interval.append progress) within).inside
    (i-41943040) (by omega)
  change permit (pos word (SparseReplay.decode thin Forty.at41943040) (i-41943040)) = true at inner
  rw [← Switch40.checkpoint.1,pos,join,show 41943040+(i-41943040)=i by omega] at inner
  exact inner

theorem conditional : Middle ↔ Clean remainder ∧ Input remainder := by
  rw [Loss40.remaining]
  unfold remainder Loss40.rest
  rw [← at48 progress,← Loss40.finish,join,join]

theorem ready {s : Snapshot}
    (tail : Segment thin word at50331648 s 11255808) (test : probe s = true) :
    Middle := Loss40.join_tail (progress.append tail) test

theorem complete (sx sy : Bool) (z : Cell) (v : Nat) :
    (z,v) ∈ frontier sx sy ↔
    Extreme sx sy (Reached word 50331648) z ∧ rank (pos word blank) z 50331648 = v := by
  apply Marks.history _ _ _ thin Landing.first_three (at48 progress)
  cases sx <;> cases sy
  · exact sw
  · exact nw
  · exact se
  · exact ne

theorem combined (z : Cell) (v : Nat) :
    (z,v) ∈ all ↔ (∃ sx sy, Extreme sx sy (Reached word 50331648) z) ∧
      rank (pos word blank) z 50331648 = v := by
  have parts : (z,v) ∈ all ↔ ∃ sx sy, (z,v) ∈ frontier sx sy := by
    simp only [all,List.mem_append,Bool.exists_bool,frontier]
    grind
  simp only [parts,complete progress]
  grind

end AtlasFrontier.SwitchGuard.Step48
