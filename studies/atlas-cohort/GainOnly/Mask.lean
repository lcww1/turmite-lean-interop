import Frontier.Replay
import TurmiteInterop.SparseReplay

/-! Compile entrance reads into masked comparisons of 16 by 16 tiles.
The layout is checked once. Each proposed endpoint can then be tested
without traversing the sparse trie separately for every target. -/
namespace AtlasFrontier.GainOnly
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

structure Test where
  key : Nat
  mask : Nat
  expected : Nat

def Test.covers (m : Test) (f : Replay.Frame) (z : Cell) (v : Nat) : Bool :=
  decide (m.key = tile f z) && decide (f.digit m.expected (slot f z) = v) &&
  (List.range f.bits).all fun k => m.mask.testBit (f.bits * slot f z + k)

def Test.pass (m : Test) (s : Snapshot) : Bool :=
  decide (s.board.lookup m.key &&& m.mask = m.expected)

def complete (r : Window) (bits : Nat) (b : Zone) (a : Packed) (ms : List Test) : Bool :=
  (r.targets b).all fun z =>
    decide ((r.frame bits).Inside z) &&
    ms.any fun m => m.covers (r.frame bits) z ((b.expand a).symbols z)

def accepts (a : Packed) (ms : List Test) (s : Snapshot) : Bool :=
  decide (s.cell = a.cell) && decide (s.heading = PowerTransfer.side a.face) &&
    ms.all fun m => m.pass s

theorem Test.sound {f : Replay.Frame} {z : Cell} {m : Test} {s : Snapshot} {v : Nat}
    (inside : f.Inside z) (ok : m.covers f z v = true) (passed : m.pass s = true) :
    read f s.board z = v := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  simp only [pass,decide_eq_true_eq] at passed
  rw [SparseReplay.read,ite_eq_left inside,← ok.1.2,← passed,ok.1.1]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Replay.Frame.digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  by_cases small : k < f.bits
  · simp [small,ok.2 k small]
  · simp [small]

/-- The premise is an equality of whole states. The history need not
stay in the terminal frame. Outside it the decoded state is zero. -/
theorem masked_entry {r : Window} {bits T : Nat} {b : Zone} {a : Packed}
    {ms : List Test} {s : Snapshot}
    (endpt : walk (ant b) blank T = decode (r.frame bits) s)
    (cut : r.finished b = true) (ok : complete r bits b a ms = true)
    (checks : accepts a ms s = true) :
    b.Entry a (TurmiteLean.Highways.orbit b.word T) := by
  rw [show walk (ant b) blank T =
      PowerTransfer.state (TurmiteLean.Highways.orbit b.word T) by
        rw [← TurmiteLean.Highways.Memory.walk_blank]
        exact PowerTransfer.walk_eq b.word TurmiteLean.Highways.blank T] at endpt
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checks
  refine ⟨by rw [shift_zero]; exact (congrArg State.cell endpt).trans checks.1.1,?_,?_⟩
  · have eq := (congrArg State.heading endpt).trans checks.1.2
    change PowerTransfer.side _ = PowerTransfer.side _ at eq
    change _ = a.face
    cases h : (TurmiteLean.Highways.orbit b.word T).heading <;>
      cases h' : a.face <;> first | rfl | (rw [h,h'] at eq; contradiction)
  intro z hz
  rw [shift_zero]
  refine (congrArg (fun st : State => st.symbols z) endpt).trans ?_
  rcases Window.cover cut hz with mem | gone
  · simp only [complete,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
    obtain ⟨inside,m,present,h⟩ := ok z mem
    exact Test.sound inside h (checks.2 m present)
  · have off : ¬ (r.frame bits).Inside z := by
      have past := gone.2
      simp only [Zone.Past,Window.region] at past
      simp only [Window.frame,Replay.Frame.Inside]
      omega
    simp [SparseReplay.decode,SparseReplay.read,off,Zone.expand,b.absent a gone.1]
end AtlasFrontier.GainOnly
