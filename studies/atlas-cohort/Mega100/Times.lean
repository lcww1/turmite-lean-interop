import Mega100.Readings
import Frontier.SparseResume
import Corner
import FinalR.Clock

/-! Extract a sharp threshold from the supplied last block. Every theorem
about the blank path in this file takes the earlier segment as an argument.
The root Mega100 discharges that argument by comparing every tile row. -/

namespace AtlasFrontier.Mega100.Times
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band a0 continuation)
open TurmiteInterop.SparseReplay
open Mega56Handoff (cut grid row window at102367232)
open LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

abbrev Prior := Segment grid (ant band) initial at102367232 102367232

variable (pre : Prior)
include pre

/-- Recover any checkpoint from the last 1,024-move block. -/
theorem atCut (i : Nat) (hi : i ≤ 1024) :
    Segment grid (ant band) initial (cut i hi) (102375424+i) :=
  (pre.append Mega56Handoff.firstEight).append
    (TurmiteInterop.ReplayCut.cut Mega56Handoff.part102376448 (by decide) hi).2.1

theorem fields (i : Nat) (hi : i ≤ 1024) :
    (orbit band.word (102375424+i)).cell = (cut i hi).cell ∧
    PowerTransfer.side (orbit band.word (102375424+i)).heading = (cut i hi).heading ∧
    (orbit band.word (102375424+i)).symbols = read grid (cut i hi).board := by
  have reached := (atCut pre i hi).from_blank.1
  change TurmiteInterop.walk (PowerTransfer.word band.word) (PowerTransfer.state blank)
    (102375424+i) = _ at reached
  rw [PowerTransfer.walk_eq,Memory.walk_blank] at reached
  exact ⟨congrArg TurmiteInterop.State.cell reached,congrArg TurmiteInterop.State.heading reached,
    congrArg TurmiteInterop.State.symbols reached⟩

theorem entered : band.Entry a0 (orbit band.word 102375435) :=
  resume_sparse (r := row) pre (by decide) (by decide) Mega56Handoff.cutoff Mega56Handoff.complete

theorem translated : Translation.Events band.word (-2,-2) 208 102375435 :=
  readings_of_entrance continuation (entered pre)

theorem clocks : Translation.Join band.word (-2,-2) 208 102375434 := by
  have c := row.from_blank (entered pre)
  refine ⟨by decide,by decide,fun h => c.allowed h,?_,?_,?_,translated pre⟩
  · change (orbit band.word (102375424+217)).cell ≠
      shift (-2,-2) 1 (orbit band.word (102375424+9)).cell
    rw [(fields pre 217 (by decide)).1, (fields pre 9 (by decide)).1]
    exact markers.1
  · change (orbit band.word (102375424+218)).cell =
      shift (-2,-2) 1 (orbit band.word (102375424+10)).cell
    rw [(fields pre 218 (by decide)).1, (fields pre 10 (by decide)).1]
    exact markers.2.1
  · intro e
    have eq := congrArg PowerTransfer.side e
    change PowerTransfer.side (orbit band.word (102375424+218)).heading =
      PowerTransfer.side (orbit band.word (102375424+10)).heading at eq
    rw [(fields pre 218 (by decide)).2.1,(fields pre 10 (by decide)).2.1] at eq
    exact markers.2.2.1 eq

theorem ink :
    (orbit band.word 102375435).symbols (-301,-185) = 10 ∧
    (orbit band.word (102375435+208)).symbols (shift (-2,-2) 1 (-301,-185)) = 9 := by
  have a := (fields pre 11 (by decide)).2.2
  have b := (fields pre 219 (by decide)).2.2
  change (orbit band.word (102375424+11)).symbols _ = _ ∧
    (orbit band.word (102375424+219)).symbols _ = _
  rw [a,b]
  rw [show shift (-2,-2) 1 (-301,-185) = (-303,-187) by decide]
  exact ⟨markers.2.2.2.1,markers.2.2.2.2.1⟩

theorem frozen (S : Nat) (lo : 102375435 ≤ S) :
    (orbit band.word S).symbols (-301,-185) = 10 ∧
    (orbit band.word (S+208)).symbols (-303,-187) = 9 := by
  obtain ⟨a,b⟩ := ink pre
  have bad : (orbit band.word (102375435+208)).symbols (shift (-2,-2) 1 (-301,-185)) ≠
      (orbit band.word 102375435).symbols (-301,-185) :=
    fun eq => (by decide : 9 ≠ 10) (b.symm.trans (eq.trans a))
  obtain ⟨l,r⟩ := Clash.frozen (translated pre) bad lo
  rw [show shift (-2,-2) 1 (-301,-185) = (-303,-187) by decide] at b r
  exact ⟨l.trans a,r.trans b⟩

end AtlasFrontier.Mega100.Times
