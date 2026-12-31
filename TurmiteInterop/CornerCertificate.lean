module

public import TurmiteInterop.ExtremeVisits
public import TurmiteInterop.SparseReplay

/-! A finite certificate for the corner frontier of an unbounded walk.
Interior tiles are covered by their outermost point. Only boundary tiles
need a per-slot check. There is no requirement that the frame be tight. -/
@[expose] public section
namespace TurmiteInterop.Itinerary.Corner
open SparseReplay
set_option autoImplicit false

variable {sx sy : Bool} {w : Word} {T k : Nat}

instance (a b : Cell) : Decidable (Beyond sx sy a b) := by
  unfold Beyond; infer_instance

theorem Beyond.chain {a b c : Cell} (ab : Beyond sx sy a b) (bc : Beyond sx sy b c) :
    Beyond sx sy a c := ⟨Int.le_trans bc.1 ab.1,Int.le_trans bc.2 ab.2⟩

theorem Beyond.unique {a b : Cell} (ab : Beyond sx sy a b) (ba : Beyond sx sy b a) :
    a = b := by
  cases sx <;> cases sy <;> simp [Beyond,orient,Prod.ext_iff] at * <;> omega

abbrev Marks := List (Cell × Nat)

namespace Marks
variable (m : Marks) (sx sy : Bool) (f : Replay.Frame) (b : Board)

def covers (z : Cell) := m.any fun p => decide (Beyond sx sy z p.1)

def point (x y i : Nat) : Cell :=
  (f.west + (16*x+i%16 : Nat), f.south + (16*y+i/16 : Nat))

def far (x y : Nat) : Cell :=
  (f.west + (16*x : Nat) + (if sx then 15 else 0),
   f.south + (16*y : Nat) + (if sy then 15 else 0))

def fits (x y : Nat) :=
  let v := b.lookup (x + ((f.width+15)/16)*y)
  v == 0 || covers m sx sy (far sx sy f x y) ||
    (List.range 256).all fun i => f.digit v i == 0 || covers m sx sy (point f x y i)

def tiles :=
  (List.range ((f.height+15)/16)).all fun y =>
    (List.range ((f.width+15)/16)).all fun x => fits m sx sy f b x y

def good (s : State) :=
  covers m sx sy (0,0) && covers m sx sy s.cell &&
  m.all fun p =>
    decide (s.symbols p.1 = p.2 ∧ (p.1 = (0,0) ∨ p.1 = s.cell ∨ p.2 ≠ 0)) &&
    m.all fun q => decide (Beyond sx sy p.1 q.1 → p.1 = q.1)

theorem beyond_of_cover (z : Cell) (h : covers m sx sy z = true) :
    ∃ p ∈ m, Beyond sx sy z p.1 := by
  simpa only [covers,List.any_eq_true,decide_eq_true_eq] using h

theorem tiled (h : tiles m sx sy f b = true) (z : Cell)
    (hz : SparseReplay.read f b z ≠ 0) : ∃ p ∈ m, Beyond sx sy z p.1 := by
  unfold SparseReplay.read at hz
  split at hz
  next hmem =>
    let x := (z.1-f.west).toNat / 16
    let y := (z.2-f.south).toNat / 16
    have r : fits m sx sy f b x y = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h y (List.mem_range.mpr (by
        unfold Replay.Frame.Inside at hmem; unfold y; omega))) x
        (List.mem_range.mpr (by unfold Replay.Frame.Inside at hmem; unfold x; omega))
    simp only [fits,Bool.or_eq_true,beq_iff_eq] at r
    rcases r with (zero|outer)|inside
    · change f.digit (b.lookup (x + ((f.width+15)/16)*y)) _ ≠ 0 at hz
      simp [zero,Replay.Frame.digit] at hz
    · obtain ⟨p,mem,hp⟩ := beyond_of_cover m sx sy _ outer
      apply Exists.intro p
      refine ⟨mem,Beyond.chain ?_ hp⟩
      unfold Replay.Frame.Inside at hmem
      cases sx <;> cases sy <;> simp [Beyond,orient,far,x,y] <;> omega
    · have r := List.all_eq_true.mp inside (slot f z)
        (List.mem_range.mpr (by unfold slot; omega))
      rw [Bool.or_eq_true,beq_iff_eq] at r
      have eq : point f x y (slot f z) = z := by
        unfold Replay.Frame.Inside at hmem
        simp [point,x,y,slot,Prod.ext_iff]
        omega
      apply beyond_of_cover
      exact eq ▸ r.resolve_left hz
  next => exact (hz rfl).elim

/-- A short list may contain zero digits at the origin or current head.
All other entries have to be visibly marked. -/
def verify (s : Snapshot) :=
  good m sx sy (SparseReplay.decode f s) && tiles m sx sy f s.board

theorem correct {s : Snapshot} (ok : verify m sx sy f s = true) (z : Cell) (v : Nat) :
    (z,v) ∈ m ↔ Extreme sx sy (Visible (SparseReplay.decode f s)) z ∧ (SparseReplay.decode f s).symbols z = v := by
  simp only [verify,good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have entries := ok.1.2
  have seen (p : Cell × Nat) (inM : p ∈ m) : Visible (SparseReplay.decode f s) p.1 := by
    unfold Visible
    rw [(entries p inM).1.1]
    exact (entries p inM).1.2
  constructor
  · intro mem
    refine ⟨⟨seen (z,v) mem,?_⟩,(entries _ mem).1.1⟩
    intro a vis dom
    have cover : ∃ p ∈ m, Beyond sx sy a p.1 := by
      rcases vis with rfl|rfl|nz
      · exact beyond_of_cover _ _ _ _ ok.1.1.1
      · exact beyond_of_cover _ _ _ _ ok.1.1.2
      exact tiled m sx sy f s.board ok.2 a nz
    obtain ⟨p,hp,more⟩ := cover
    have eq : z = p.1 := (entries (z,v) mem).2 p hp (dom.chain more)
    rw [← eq] at more
    exact more.unique dom
  · rintro ⟨⟨vis,extreme⟩,eq⟩
    have cover : ∃ p ∈ m, Beyond sx sy z p.1 := by
      rcases vis with rfl|rfl|nz
      · exact beyond_of_cover _ _ _ _ ok.1.1.1
      · exact beyond_of_cover _ _ _ _ ok.1.1.2
      exact tiled m sx sy f s.board ok.2 z nz
    obtain ⟨⟨a,j⟩,mem,dom⟩ := cover
    have h : a = z := extreme a (seen _ mem) dom
    subst a
    have eq' : (SparseReplay.decode f s).symbols z = j := (entries _ mem).1.1
    rwa [← eq,eq']

/-- Exact coordinates and exact historical departure counts. The run
must start from blank and its final state must equal the decoded frame. -/
theorem history {s : Snapshot} (c : FirstChange w k)
    (eq : walk w blank T = SparseReplay.decode f s) (ok : verify m sx sy f s = true)
    (z : Cell) (v : Nat) :
    (z,v) ∈ m ↔ Extreme sx sy (Reached w T) z ∧ rank (pos w blank) z T = v := by
  rw [correct m sx sy f ok,← eq,extreme_iff c.mixed]
  constructor
  · rintro ⟨e,phase⟩
    exact ⟨e,(c.exact e).1.trans phase⟩
  · rintro ⟨e,count⟩
    exact ⟨e,(c.exact e).1.symm.trans count⟩

end Marks
end TurmiteInterop.Itinerary.Corner
