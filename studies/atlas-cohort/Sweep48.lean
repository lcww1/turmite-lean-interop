import Sweep48.Gap
import Sweep48.Double

/-! Complete lifetimes of the only two entries without a loss in the
intervening interval. The second of two consecutive pairs removes the
long-lived site and the one-move replacement of the first pair. -/
namespace AtlasFrontier.SwitchGuard.Gap48
open Extension (at52337057 at52337058 at52337059)
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay
open LastFailure LastFailure.Switch
set_option autoImplicit false
attribute [local irreducible] walk

theorem consecutive : First ∧ Second := by
  obtain ⟨f,s,_⟩ := doubles Loss48.finish
  exact ⟨f,s⟩

theorem ranks :
    rank (pos word blank) (-288,623) 52337057 = 1 ∧
    rank (pos word blank) (-289,622) 52337057 = 3 ∧
    rank (pos word blank) (-290,581) 52337058 = 2 ∧
    rank (pos word blank) (-289,623) 52337058 = 0 :=
  (doubles Loss48.finish).2.2

/-- The times are unrestricted. Extremality cannot return after a loss. -/
theorem lifetimes (t : Nat) :
    (Extreme false true (Reached word t) (-290,581) ↔ 51667423 ≤ t ∧ t < 52337059) ∧
    (Extreme true false (Reached word t) (488,294) ↔ t = 52330092) := by
  have north := (exact_changes 51667423 (by decide) (by decide)
    false true (-290,581)).1.mpr (by decide +kernel)
  have south := (exact_changes 52330092 (by decide) (by decide)
    true false (488,294)).1.mpr (by decide +kernel)
  have immediate := (exact_changes 52330093 (by decide) (by decide)
    true false (488,294)).2.mpr (by decide +kernel)
  refine ⟨north.1.lifetime_iff (b:=52337059) north.2 consecutive.2.1 consecutive.2.2.2.1 t,?_⟩
  rw [south.1.lifetime_iff (b:=52330093) south.2 immediate.1 immediate.2 t]
  omega

theorem finish : walk word blank 52337059 = decode thin at52337059 := by
  rw [show 52337059 = 52332729+4330 by decide,← join,Loss48.finish,extra.destination]

theorem endpoint :
    pos word blank 52337059 = (-290,623) ∧ dir word blank 52337059 = .west := by
  rw [pos,dir,finish]
  exact ⟨rfl,rfl⟩

def rest := walk word (decode thin at52337059) 9250397

theorem remaining : Middle ↔ Clean rest ∧ Input rest := by
  rw [Loss48.remaining]
  unfold Loss48.rest rest
  rw [← Loss48.finish,← finish,join,join]

theorem join_tail {c : Snapshot}
    (tail : Segment thin word at52337059 c 9250397) (ok : probe c = true) :
    Middle := Loss48.join_tail (extra.append tail) ok

theorem candidate (tail : Segment thin word at52337059 Candidate.proposed 9250397) :
    Entrance 62357192 := entrance (join_tail tail Candidate.accepts)

end AtlasFrontier.SwitchGuard.Gap48

namespace AtlasFrontier.SwitchGuard.Loss48
open Events
set_option autoImplicit false

private def insertByX (a : Loss) : List Loss → List Loss
  | [] => [a]
  | b :: bs => if a.site.1 ≤ b.site.1 then a :: b :: bs else b :: insertByX a bs

/-- Number of displaced sites in order of increasing x within one corner. -/
def byX (sx sy : Bool) (rs : List Loss) (size : Loss → Nat) : List Nat :=
  let part := rs.filter fun r => r.east == sx && r.north == sy
  (part.foldr insertByX []).map size

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem pattern (sx sy : Bool) :
    byX sx sy rows (fun r => (displaced r).length) =
      byX sx sy Loss40.rows (fun r => (Loss40.displaced r).length) := by
  cases sx <;> cases sy <;> decide +kernel

end AtlasFrontier.SwitchGuard.Loss48

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

/-- A joint loss of distinct sites exhausts the global two-loss bound. -/
theorem exhaust {w : Word} {t : Nat} {u v : Bool} {a b : Cell}
    (j : Joint w u v a b t) (ne : a ≠ b) (sx sy : Bool) (z : Cell) :
    (Extreme sx sy (Reached w t) z ∧ ¬ Extreme sx sy (Reached w (t+1)) z) ↔
      sx = u ∧ sy = v ∧ (z = a ∨ z = b) := by
  constructor
  · rintro ⟨before,after⟩
    obtain ⟨p,q,h⟩ := two_losses w t
    have f := h _ _ _ j.1 j.2.2.1
    have s := h _ _ _ j.2.1 j.2.2.2
    have e := h _ _ _ before after
    grind
  · rintro ⟨rfl,rfl,rfl|rfl⟩
    · exact ⟨j.1,j.2.2.1⟩
    · exact ⟨j.2.1,j.2.2.2⟩

theorem last_two (sx sy : Bool) (z : Cell) :
    ((Extreme sx sy (Reached word 52337057) z ∧ ¬ Extreme sx sy (Reached word 52337058) z) ↔
      sx = false ∧ sy = true ∧ (z = (-288,623) ∨ z = (-289,622))) ∧
    ((Extreme sx sy (Reached word 52337058) z ∧ ¬ Extreme sx sy (Reached word 52337059) z) ↔
      sx = false ∧ sy = true ∧ (z = (-290,581) ∨ z = (-289,623))) :=
  ⟨exhaust consecutive.1 (by decide) sx sy z,exhaust consecutive.2 (by decide) sx sy z⟩

end AtlasFrontier.SwitchGuard.Gap48

namespace AtlasFrontier.SwitchGuard.Gap48
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
set_option autoImplicit false
attribute [local irreducible] walk

/-- At consecutive double losses the intervening landing is extreme
at that instant alone, in the common order of the two losses. -/
theorem middle_lifetime {w : Word} {t : Nat} {u v x y : Bool} {a b c d : Cell}
    (j : Joint w u v a b t) (ne : a ≠ b)
    (k : Joint w x y c d (t+1)) (diff : c ≠ d) (s : Nat) :
    Extreme u v (Reached w s) (pos w blank (t+1)) ↔ s = t+1 := by
  obtain ⟨rfl,rfl⟩ := j.follows ne k diff
  obtain ⟨atHead,lost⟩ := k.at_head diff
  have fresh := (j.1.replacement j.2.2.1).1
  rw [atHead.lifetime_iff (b := t+2) (fun e => fresh e.1) atHead lost s]
  omega

set_option maxRecDepth 65536 in
theorem middle (s : Nat) :
    pos word blank 52337058 = (-289,623) ∧
    (Extreme false true (Reached word s) (-289,623) ↔ s = 52337058) := by
  have xy (z : Cell) (o : Outer false true (-288,623) (-289,622) z) :
      z = (-289,623) := by
    obtain ⟨x,y⟩ := o
    apply Prod.ext
    · exact x
    · change -z.2 = -(623 : Int) at y
      change z.2 = (623 : Int)
      omega
  have on : pos word blank 52337058 = (-289,623) := xy _ (consecutive.1.outer (by decide))
  refine ⟨on,?_⟩
  rw [← on]
  exact middle_lifetime consecutive.1 (by decide) consecutive.2 (by decide) s

end AtlasFrontier.SwitchGuard.Gap48
