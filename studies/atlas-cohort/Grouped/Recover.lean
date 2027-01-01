import Grouped.Residue
import Short2500Wide.Sparse

/-! A finite class cover converts sums of snapshot phases to a departure
count residue. The old phases need not vanish or even sum to less than
the alphabet size. The covering obligation is linear integer arithmetic
once the drift and rectangular hull are specified. -/
namespace AtlasFrontier.Grouped
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple Short2500Wide
open TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] TurmiteLean.Highways.orbit

theorem recover {r : Short16.Entry} {c : Short62.Claim} {B : Panel}
    (hc : r.c = c) (hb : r.box = B)
    {f : TurmiteInterop.Replay.Frame} {s t : Snapshot}
    (start : Segment f (ant c.band) initial s c.obs)
    (finish : Segment f (ant c.band) initial t (c.obs+c.lag))
    (a : Cell) (zs : List Cell) (nd : zs.Nodup)
    (inside : zs.all (fun z => decide (driftKey c.drift z = driftKey c.drift a)) = true)
    (cover : ∀ x : Cell, B.Inside x → ∀ k : Int,
      x.1 - a.1 = k*c.drift.1 → x.2 - a.2 = k*c.drift.2 → x ∈ zs)
    (m n : Nat)
    (old : (zs.map (read f s.board)).sum = m)
    (last : (zs.map (read f t.board)).sum = n) :
    amount (plan r) a % (ant c.band).turns.length =
      ((ant c.band).turns.length - m % (ant c.band).turns.length + n) %
        (ant c.band).turns.length := by
  have enclosed : ∀ x, r.box.Inside x →
      (x ∈ zs ↔ driftKey r.c.drift x = driftKey r.c.drift a) := by
    rw [hc, hb]
    intro x hx
    refine ⟨fun mem => of_decide_eq_true (List.all_eq_true.mp inside x mem), ?_⟩
    intro key
    simp only [driftKey,Prod.mk.injEq] at key
    apply cover x hx (copyIndex c.drift x - copyIndex c.drift a) <;>
      rw [Int.sub_mul] <;> omega
  have law := residue r a zs nd enclosed
  subst c
  unfold Short62.Claim.word at law
  rw [(Sparse.state_at finish).2.2, (Sparse.state_at start).2.2, old, last] at law
  exact law

end AtlasFrontier.Grouped
