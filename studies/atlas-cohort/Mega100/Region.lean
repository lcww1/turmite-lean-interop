import Mega100.Times

/-! Recover the agreement on the southwest sector at any earlier start
on a translating tail, then read off the fixed phase-10/phase-9 pair. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] orbit

/-- The fields on a certified region already agree throughout the translating
reading tail. An earlier unequal pair would persist to a late agreement.
Membership of the early path in that region is not assumed. -/
theorem Rectangle.region_matches_from_events {w : Word} {W : Panel} {T E S p : Nat}
    {d : Cell} {R : Cell → Prop} (r : Rectangle w E p d W) (reg : Rectangle.Region w E d W R)
    (tr : Translation.Events w d p T) (lo : T ≤ S) (m : Nat) :
    Matches R d m (orbit w (S+p*m)) (orbit w S) := by
  have once (t : Nat) (ht : T ≤ t) :
      Matches R d 1 (orbit w (t+p)) (orbit w t) := by
    refine ⟨congrArg Reading.cell (tr t ht),congrArg Reading.heading (tr t ht),?_⟩
    intro z hz
    have late := (r.region_matches reg (Nat.le_max_right t E) 1).field z hz
    rw [Nat.mul_one] at late
    exact Classical.byContradiction fun bad =>
      conflict_persists (T := t) (fun i hi => tr i (Nat.le_trans ht hi)) bad (Nat.le_max_left t E) late
  induction m with
  | zero => simp; exact ⟨by simp,rfl,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have step := once (S+p*m) (by omega)
    refine ⟨by rw [step.cell,ih.cell,next_shift],step.heading.trans ih.heading,?_⟩
    intro z hz
    rw [← next_shift,step.field _ (reg.forward _ hz m),ih.field _ hz]

namespace Mega100.Times
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
open TurmiteInterop.SparseReplay
open Mega56Handoff (cut grid)
open LastFailure Rectangle
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false

def sector (z : Cell) := z.1 ≤ -302 ∧ z.2 ≤ -185

theorem closed : BoxClosed sector := by
  intro a b c d z _ hb _ hd h
  exact ⟨Int.le_trans h.2.1 hb.1,Int.le_trans h.2.2.2 hd.2⟩

theorem sub : ∀ z, wide.frame.Inside z → sector z := by
  intro z h
  simp only [wide,Panel.Inside,sector] at *
  omega

theorem ahead (z : Cell) (mem : sector z) (n : Nat) : sector (shift (-2,-2) n z) := by
  simp only [sector,shift] at *
  omega

private theorem west {d : Side} (e : PowerTransfer.side d = .west) : d = .west := by
  cases d <;> first | rfl | contradiction

variable (pre : Prior)
include pre

/-- The unbounded sector at the later entrance is obtained by comparing
1,456 cells. Further sites lie outside the frame of the verified segment. -/
theorem southwest (z : Cell) (h : sector z) :
    (orbit band.word 102375679).symbols z = (wide.expand beginCycle).symbols z := by
  change (orbit band.word (102375424+255)).symbols _ = _
  rw [(fields pre 255 (by decide)).2.2]
  by_cases mem : inspected.Inside z
  · exact of_decide_eq_true (List.all_eq_true.mp checked z (inspected.covers mem))
  have out : ¬ grid.Inside z := by
    change ¬ (⟨-317,-275,595,557,4⟩ : TurmiteInterop.Replay.Frame).Inside z
    simp only [sector,inspected,Panel.Inside,TurmiteInterop.Replay.Frame.Inside] at *
    omega
  have far : ¬ wide.frame.Inside z := by
    simp only [wide,inspected,Panel.Inside] at *
    omega
  simp [TurmiteInterop.SparseReplay.read,out,Zone.expand,Zone.raw,far]

theorem entry : wide.Entry beginCycle (orbit wide.word 102375679) := by
  rw [show wide.word = band.word from rfl]
  obtain ⟨_,_,_,_,_,_,_,_,_,cell,dir⟩ := markers
  obtain ⟨xy,head,_⟩ := fields pre 255 (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [shift_zero]
    exact xy.trans cell
  · exact west (head.trans dir)
  · rintro z ⟨x,k,hx,rfl⟩
    rw [shift_zero]
    rw [show wide.drift = (-2,-2) from rfl]
    exact southwest pre _ (ahead x (sub x hx.1) k)

theorem passes : Rectangle band.word 102375679 208 (-2,-2) wide.frame :=
  Rectangle.of_checked (z := endCycle) (entry pre) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem region : Region band.word 102375679 (-2,-2) wide.frame sector := by
  refine ⟨sub,ahead,?_,?_⟩
  · intro z hz off
    simp only [wide,sector,Panel.Inside,shift] at *
    omega
  · intro z hz off
    rw [southwest pre z hz]
    simp [Zone.expand,Zone.raw,off]

/-- The right-hand cell of the unequal pair belongs to the region.
The digits remain 10 and 9 even when the lag grows. -/
theorem constant_pair (S m : Nat) (lo : 102375435 ≤ S) (hm : 0 < m) :
    (orbit band.word S).symbols (-301,-185) = 10 ∧
    (orbit band.word (S+208*m)).symbols (shift (-2,-2) m (-301,-185)) = 9 := by
  obtain ⟨left,right⟩ := frozen pre S lo
  refine ⟨left,?_⟩
  cases m with
  | zero => omega
  | succ n =>
    have later := (passes pre).region_matches_from_events (region pre)
      (translated pre) (S := S+208) (by omega) n
    have time : S+208*(n+1) = S+208+208*n := by omega
    have site : shift (-2,-2) (n+1) (-301,-185) = shift (-2,-2) n (-303,-187) := by
      simp only [shift,Prod.mk.injEq]; omega
    rw [time,site]
    exact (later.field _ (by unfold sector; decide : sector (-303,-187))).trans right

end Mega100.Times
end AtlasFrontier
