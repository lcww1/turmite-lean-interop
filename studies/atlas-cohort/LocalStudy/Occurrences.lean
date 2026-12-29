import Frontier726.Trail

/-! The generic local checker works with arbitrary donor states. Here we
add a stronger record of which earlier portion of the same blank orbit
was used, with exact observation equality on every interior step. -/
namespace AtlasFrontier.Short.Through726
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

structure Hit (w : Word) where
  earlier : Nat
  later : Nat
  delta : Cell
  count : Nat
  before : earlier+16 ≤ later
  within : 256 ≤ earlier ∧ later+16 ≤ 4096
  moved : delta ≠ (0,0)
  same : ∀ i, i < 16 →
    pos w blank (later+i) = shift delta (pos w blank (earlier+i)) ∧
    dir w blank (later+i) = dir w blank (earlier+i) ∧
    old w blank (later+i) = old w blank (earlier+i)

def addHit {w : Word} {a b c : Snapshot} {sites : List Cell} {s t : Nat}
    (first : Segment wide w initial a s) (second : Segment wide w initial c t)
    (src : LocalReplay.sourceCheck wide w a 16 b sites = true)
    (v : Cell) (times : s+16 ≤ t ∧ 256 ≤ s ∧ t+16 ≤ 4096)
    (nz : v ≠ (0,0))
    (ok : (decide (c.cell = shift v a.cell ∧ c.heading = a.heading) &&
      sites.all (fun z => decide (read wide c.board (shift v z) = read wide a.board z))) = true) :
    Hit w := by
  obtain ⟨pose,ink⟩ := Bool.and_eq_true_iff.mp ok
  have p := of_decide_eq_true pose
  have m : LocalReplay.Match (decode wide a) (decode wide c) sites v :=
    ⟨p.1,p.2,fun z h => of_decide_eq_true (List.all_eq_true.mp ink z h)⟩
  refine ⟨s,t,v,sites.length,times.1,times.2,nz,?_⟩
  intro i hi
  unfold pos dir old
  rw [second.resume,first.resume]
  exact (LocalReplay.source src).observation m hi

structure Log where
  track : Track
  blocks : List (Hit (ant track.row.band))
  number : blocks.length = track.hits
  volume : (blocks.map Hit.count).sum = track.footprint
  separated : (blocks.map Hit.later).Pairwise (fun x y => x+16 ≤ y)

end AtlasFrontier.Short.Through726
