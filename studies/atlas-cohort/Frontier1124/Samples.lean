import Frontier1124.Sample1
import Frontier1124.Sample2
import Frontier1124.Sample3
import Frontier1124.Sample4
import Frontier1124.Sample5
import Frontier1124.Sample6
import Frontier1124.Long

/-! The six selected rules have an independent blank proof at move
8192. The new rule also has a separate plan through move 16384. -/
namespace AtlasFrontier.Short.Through1124
open TurmiteInterop TurmiteInterop.SparseReplay
open Through876 (Plans seedTimes)
open Frequency (Edge Certified)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

structure Sample where
  rule : Word
  frame : Replay.Frame
  start : Snapshot
  last : Snapshot
  program : Plans rule
  edges : List (Edge rule program)
  proof : Certified frame rule start last program edges 16
  left : ∀ e ∈ edges, ∀ k, k < 16 → letter rule (old rule blank (e.later+k)) = .left

theorem Sample.endpoint (s : Sample) :
    walk s.rule blank (256 + s.program.length*256) = SparseReplay.decode s.frame s.last :=
  s.proof.replay.from_blank.1

def Sample.sources (s : Sample) := (seedTimes s.program).length
def Sample.uses (s : Sample) := s.edges.length
def Sample.changed (s : Sample) := s.edges.countP (fun e => 0 < e.different)
def Sample.full (s : Sample) := s.edges.countP (fun e => e.different == 16)
def Sample.differences (s : Sample) := (s.edges.map Edge.different).sum
def Sample.active (s : Sample) := (s.edges.map (fun e => e.later / 256)).eraseDups.length
def Sample.sites (s : Sample) := (s.edges.map Edge.sites).sum

def timed : List Sample := [
  ⟨_,_,_,_,_,_,Sample1.certified,Sample1.all_left⟩,
  ⟨_,_,_,_,_,_,Sample2.certified,Sample2.all_left⟩,
  ⟨_,_,_,_,_,_,Sample3.certified,Sample3.all_left⟩,
  ⟨_,_,_,_,_,_,Sample4.certified,Sample4.all_left⟩,
  ⟨_,_,_,_,_,_,Sample5.certified,Sample5.all_left⟩,
  ⟨_,_,_,_,_,_,Sample6.certified,Sample6.all_left⟩]

def longer : Sample := ⟨_,_,_,_,_,_,Long.certified,Long.all_left⟩

theorem sample_counts :
    timed.length = 6 ∧ (timed.map (fun s => s.rule.turns)).Nodup ∧
    timed.all (fun s => s.program.length == 31) = true ∧
    timed.all (fun s => s.edges.all (fun e => e.sites == 4)) = true ∧
    (timed.map Sample.sources).sum = 11 ∧ (timed.map Sample.uses).sum = 299 ∧
    (timed.map Sample.changed).sum = 292 ∧ (timed.map Sample.full).sum = 126 ∧
    (timed.map Sample.differences).sum = 3724 := by decide +kernel

/-- The per-source witness table in sample order. Times refer to departures. -/
def Sample.profile (s : Sample) : List (Nat × Nat) :=
  (seedTimes s.program).map (fun t => (t,(s.edges.map Edge.earlier).count t))

theorem sample_profiles :
    timed.map Sample.profile = [
      [(336,58),(704,56)], [(352,16),(448,16)], [(256,31),(576,29)],
      [(384,17),(416,21)], [(272,16)], [(288,21),(400,18)]] ∧
    timed.all (fun s => s.edges.all (fun e => e.earlier % 16 == 0 && e.later % 16 == 0)) = true ∧
    longer.edges.all (fun e => e.earlier % 16 == 0 && e.later % 16 == 0) = true :=
  by decide +kernel

theorem long_counts :
    longer.rule.turns = Sample5.rule.turns ∧ longer.program.length = 63 ∧
    seedTimes longer.program = [272,464] ∧
    (longer.edges.map Edge.earlier).count 272 = 40 ∧
    (longer.edges.map Edge.earlier).count 464 = 28 ∧
    longer.uses = 68 ∧ longer.active = 39 ∧ longer.sites = 272 ∧
    longer.changed = 52 ∧ longer.full = 9 ∧ longer.differences = 536 := by decide +kernel

open RunLLLLLRLLLLRRRLRR TurmiteLean.Highways.Frontier.LLLLLRLLLLRRRLRR in
theorem both_proofs :
    Segment wide (ant band) initial at16384 16384 ∧
    Segment wide (ant band) at256 at16384 16128 ∧
    walk (ant band) blank 16384 = SparseReplay.decode wide at16384 :=
  ⟨Long.replay, track.tail, longer.endpoint⟩

theorem reject_higher :
    ¬ Frequency.Certified Long.grid Long.rule RunLLLLLRLLLLRRRLRR.at256
      RunLLLLLRLLLLRRRLRR.at16384 Long.program Long.edges 29 := by
  intro h
  have bound := h.frequent (t := 464) (by decide +kernel)
  exact (by decide +kernel : ¬ 29 ≤ (Long.edges.map Edge.earlier).count 464) bound

end AtlasFrontier.Short.Through1124
