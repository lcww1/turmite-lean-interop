import GainThirtyTwo.Capture

/-! Re-align the frame so all 37 cells lie in a single 16×16 tile.
This theorem is geometric. It does not require or prove that the blank
trajectory stays in any particular frame. -/
namespace AtlasFrontier.GainThirtyTwo.Projection
open TurmiteInterop TurmiteInterop.SparseReplay GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def Single (f : Replay.Frame) :=
  ∃ k, ∀ z ∈ tests, f.Inside z ∧ tile f z = k

private theorem bounds :
    (-175,90) ∈ tests ∧ (-168,99) ∈ tests ∧
    (tests.all fun z => decide (-175 ≤ z.1 ∧ z.1 ≤ -168 ∧ 90 ≤ z.2 ∧ z.2 ≤ 99)) = true :=
  by decide +kernel

/-- The lower-left probe must fit in the first nine columns and the
first seven rows of its tile. Both extreme points are actually sampled. -/
theorem alignment (f : Replay.Frame) :
    Single f ↔ f.Inside (-175,90) ∧ f.Inside (-168,99) ∧
      (-175-f.west).toNat%16 ≤ 8 ∧ (90-f.south).toNat%16 ≤ 6 := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨a,lo⟩ := h _ bounds.1
    obtain ⟨b,hi⟩ := h _ bounds.2.1
    refine ⟨a,b,?_⟩
    simp only [Replay.Frame.Inside,tile] at a b lo hi
    have m : 0 < (f.width+15)/16 := by omega
    have v : (90-f.south).toNat/16 ≤ (99-f.south).toNat/16 := by omega
    have le := Nat.mul_le_mul_left ((f.width+15)/16) v
    have eq : (90-f.south).toNat/16 = (99-f.south).toNat/16 := by
      apply Nat.le_antisymm v
      apply Nat.le_of_not_lt
      intro lt
      have := Nat.mul_lt_mul_of_pos_left lt m
      omega
    omega
  refine fun ⟨a,b,x,y⟩ => ⟨tile f (-175,90),?_⟩
  intro z mem
  have limits := of_decide_eq_true (List.all_eq_true.mp bounds.2.2 z mem)
  simp only [Replay.Frame.Inside,tile] at a b ⊢
  rw [show (z.2-f.south).toNat/16 = (90-f.south).toNat/16 by omega]
  omega

def frame (o : Cell) : Replay.Frame := ⟨o.1,o.2,400,400,3⟩

def origins : List Cell :=
  (List.range 8).flatMap fun (i : Nat) => (List.range 7).map fun (j : Nat) => ((i:Int)-198,(j:Int)-204)

/-- All origins that put the sample in one tile while covering the given
rectangle. The rectangle is selected from a numerical prediction. -/
theorem placements :
    origins.Nodup ∧ origins.length = 56 ∧ ∀ o, o ∈ origins ↔
      (frame o).Inside (-189,-197) ∧ (frame o).Inside (201,189) ∧ Single (frame o) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [alignment]
  simp only [origins,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,frame,Replay.Frame.Inside]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+198).toNat,by omega,(y+204).toNat,by omega,by omega,by omega⟩

abbrev aligned := frame (-191,-198)

def oneWord (q : Nat) : Nat := pack (fun z => aligned.digit q (slot aligned z)) tests

theorem one_word (a : Snapshot) :
    oneWord (a.board.lookup 451) = stamp (decode aligned a) := by
  have ok : (tests.all fun z => decide (aligned.Inside z ∧ tile aligned z = 451)) = true :=
    by decide +kernel
  have eq {z : Cell} (mem : z ∈ tests) :
      aligned.digit (a.board.lookup 451) (slot aligned z) = read aligned a.board z := by
    obtain ⟨inside,key⟩ := of_decide_eq_true (List.all_eq_true.mp ok z mem)
    rw [SparseReplay.read,ite_eq_left inside,key]
  exact pack_eq (fun _ h => eq h)

/-- A single lookup serves all the terminal phase tests. This changes
the layout of the input snapshot, leaving the guard in force. -/
def oneTile (a : Snapshot) (n : Nat) : Option Reading :=
  (GuardedReplay.loop allow aligned w n (MovingReplay.Cursor.start a)).map fun b =>
    ⟨⟨b.cell,b.heading⟩,oneWord (b.board.lookup 451)⟩

theorem one_equivalent (a : Snapshot) (n : Nat) : oneTile a n = capture aligned a n := by
  unfold oneTile capture
  cases GuardedReplay.loop allow aligned w n (MovingReplay.Cursor.start a) with
  | none => rfl
  | some b => simp only [Option.map_some,one_word]; rfl

end AtlasFrontier.GainThirtyTwo.Projection
