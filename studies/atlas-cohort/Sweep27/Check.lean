import Sweep22.Sound
import TurmiteInterop.CornerLoss

/-! Check the instant before a proposed loss, then the very next landing.
The head is tested separately even at a visible site with nonzero ink. -/
namespace AtlasFrontier.Events
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Sweep22
set_option autoImplicit false

structure Loss where
  east : Bool
  north : Bool
  site : Cell
  count : Nat
  time : Nat
  source : Cell
  landing : Cell
deriving DecidableEq, Repr

namespace Loss

def test (r : Loss) (f : Replay.Frame) (w : Word) (a : Snapshot) (n : Nat) : Bool :=
  match MovingReplay.run f w n a with
  | none => false
  | some b =>
    let s := decode f b
    let m := canopy r.east r.north r.site 1024
    decide (s.cell = r.source ∧ (step w s).cell = r.landing ∧
      s.symbols r.site = r.count ∧ r.count ≠ 0 ∧
      Beyond r.east r.north r.site r.landing ∧ r.landing ≠ r.site) &&
    m.covers r.east r.north (0,0) && m.covers r.east r.north s.cell &&
    m.tiles r.east r.north f b.board

def Holds (r : Loss) (w : Word) (T : Nat) :=
  T < r.time ∧
  pos w blank (r.time-1) = r.source ∧ pos w blank r.time = r.landing ∧
  (∀ t, T ≤ t → (Extreme r.east r.north (Reached w t) r.site ↔ t < r.time)) ∧
  (∀ t, T ≤ t → t < r.time →
    rank (pos w blank) r.site t = r.count ∧
    (pos w blank t = r.site ↔ t+1 = r.time ∧ r.source = r.site))

private theorem mono (X : Nat → Cell) (z : Cell) {m n : Nat} (le : m ≤ n) :
    rank X z m ≤ rank X z n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank]; split <;> omega

theorem witness {w : Word} {a : Snapshot} {f : Replay.Frame} {k t n : Nat} {r : Loss}
    (c : FirstChange w k) (before : walk w blank t = decode f a)
    (ok : r.test f w a n = true) (when : t+n+1 = r.time) :
    Extreme r.east r.north (Reached w (t+n)) r.site ∧
    rank (pos w blank) r.site (t+n) = r.count ∧
    pos w blank (t+n) = r.source ∧ pos w blank r.time = r.landing ∧
    Beyond r.east r.north r.site r.landing ∧ r.landing ≠ r.site := by
  unfold test at ok
  cases done : MovingReplay.run f w n a with
  | none => simp [done] at ok
  | some b =>
    simp only [done,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨src,dst,digit,nz,over,ne⟩,origin⟩,head⟩,tiles⟩ := ok
    rw [MovingReplay.run_eq] at done
    have eq : walk w blank (t+n) = decode f b := by
      have split (i : Nat) : walk w blank (t+i) = walk w (walk w blank t) i := by
        induction i with
        | zero => rfl
        | succ i ih => exact congrArg (step w) ih
      rw [split,before,(run_sound done).destination]
    have e : Extreme r.east r.north (Reached w (t+n)) r.site := by
      rw [extreme_iff c.mixed,eq]
      refine ⟨Or.inr (Or.inr (by rw [digit]; exact nz)),?_⟩
      rintro u (rfl|here|ink) beyond
      · exact pinned beyond (Marks.beyond_of_cover _ _ _ _ origin)
      · subst u
        exact pinned beyond (Marks.beyond_of_cover _ _ _ _ head)
      · exact pinned beyond (Marks.tiled _ _ _ _ _ tiles _ ink)
    have atSrc : pos w blank (t+n) = r.source := by rw [pos,eq]; exact src
    have atDst : pos w blank r.time = r.landing := by
      rw [← when,pos,walk,eq]
      exact dst
    have finalCount : rank (pos w blank) r.site (t+n) = r.count := by
      rw [(c.local_count e.exposed).1,ink,eq]
      exact digit
    exact ⟨e,finalCount,atSrc,atDst,over,ne⟩

theorem sound {w : Word} {a : Snapshot} {f : Replay.Frame} {T k t n : Nat} {r : Loss}
    (c : FirstChange w k)
    (first : Extreme r.east r.north (Reached w T) r.site ∧
      rank (pos w blank) r.site T = r.count)
    (before : walk w blank t = decode f a)
    (ok : r.test f w a n = true)
    (when : t+n+1 = r.time) (after : T < r.time) : r.Holds w T := by
  obtain ⟨e,finalCount,atSrc,atDst,over,ne⟩ := witness c before ok when
  refine ⟨after,by rw [show r.time-1=t+n by omega]; exact atSrc,atDst,?_,?_⟩
  · intro u lo
    refine ⟨fun later => Nat.lt_of_not_le fun h =>
      ne (later.2 _ ⟨_,h,atDst⟩ over),fun hi => first.1.between e lo (by omega)⟩
  · intro u lo hi
    have l := mono (pos w blank) r.site lo
    have h := mono (pos w blank) r.site (show u ≤ t+n by omega)
    have count := first.2
    refine ⟨by omega,?_⟩
    by_cases last : u = t+n
    · subst u
      rw [atSrc,when]
      simp
    have inc := mono (pos w blank) r.site (show u+1 ≤ t+n by omega)
    refine ⟨fun hit => ?_,fun q => by omega⟩
    rw [rank,ite_eq_left hit.symm] at inc
    omega

end Loss
end AtlasFrontier.Events
