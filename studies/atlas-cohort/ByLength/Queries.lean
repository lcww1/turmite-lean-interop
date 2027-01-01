import Grouped.Forced
import Sample418.Length

/-! Bind a proposed residue test to the precise set of board cells
needed by its rectangular cover. Repeated comparisons may share a
class. A class disjoint from the hull costs no endpoint reads. -/
namespace AtlasFrontier.ByLength
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.SparseReplay
open Short1300.Mask Short2000.Triple Short2500Wide
open TurmiteLean.Highways.Frontier
set_option autoImplicit false
attribute [local irreducible] TurmiteLean.Highways.orbit

structure Query where
  label : Cell
  cells : List Cell
  first : Nat
  last : Nat

def Query.answer (k : Nat) (q : Query) := (q.label, Residue.net k q.first q.last)

def Query.Measured (r : Short16.Entry) (q : Query) : Prop :=
  (∀ x, x ∈ q.cells ↔ r.box.Inside x ∧ driftKey r.c.drift x = driftKey r.c.drift q.label) ∧
  (q.cells.map (TurmiteLean.Highways.orbit r.c.word r.c.obs).symbols).sum = q.first ∧
  (q.cells.map (TurmiteLean.Highways.orbit r.c.word (r.c.obs+r.c.lag)).symbols).sum = q.last ∧
  amount (plan r) q.label % (ant r.c.band).turns.length =
    Residue.net (ant r.c.band).turns.length q.first q.last

/-- Both the complete list of possible representatives and their endpoint sums. -/
theorem measure {r : Short16.Entry} {c : Short62.Claim} {B : Panel}
    (hc : r.c = c) (hb : r.box = B)
    {f : TurmiteInterop.Replay.Frame} {s t : Snapshot}
    (start : Segment f (ant c.band) initial s c.obs)
    (finish : Segment f (ant c.band) initial t (c.obs+c.lag))
    {q : Query} (nd : q.cells.Nodup)
    (inside : q.cells.all (fun x => decide
      (B.Inside x ∧ driftKey c.drift x = driftKey c.drift q.label)) = true)
    (cover : ∀ x : Cell, B.Inside x → ∀ j : Int,
      x.1 - q.label.1 = j*c.drift.1 → x.2 - q.label.2 = j*c.drift.2 → x ∈ q.cells)
    (old : (q.cells.map (read f s.board)).sum = q.first)
    (last : (q.cells.map (read f t.board)).sum = q.last) :
    q.Measured r := by
  subst c
  subst B
  have eq : ∀ x, x ∈ q.cells ↔ r.box.Inside x ∧
      driftKey r.c.drift x = driftKey r.c.drift q.label := by
    intro x
    refine ⟨fun mem => of_decide_eq_true (List.all_eq_true.mp inside x mem), ?_⟩
    rintro ⟨hx, key⟩
    simp only [driftKey, Prod.mk.injEq] at key
    apply cover x hx (copyIndex r.c.drift x - copyIndex r.c.drift q.label) <;>
      rw [Int.sub_mul] <;> omega
  have before : (q.cells.map (TurmiteLean.Highways.orbit r.c.word r.c.obs).symbols).sum =
      q.first := by rw [Short62.Claim.word, (Sparse.state_at start).2.2, old]
  have after : (q.cells.map
      (TurmiteLean.Highways.orbit r.c.word (r.c.obs+r.c.lag)).symbols).sum = q.last := by
    rw [Short62.Claim.word, (Sparse.state_at finish).2.2, last]
  refine ⟨eq, before, after, ?_⟩
  rw [← before, ← after]
  exact Grouped.residue r q.label q.cells nd fun x h => by rw [eq, and_iff_right h]

def requests (t : Trial) : List (Cell × Nat) := t.probes.flatMap fun q =>
  [(q.site, q.before), (move t.step q.offset q.site, q.after)]

def Budget (t : Trial) (qs : List Query) (k n : Nat) : Prop :=
  (qs.map Query.label).Nodup ∧ (qs.flatMap Query.cells).Nodup ∧
  (qs.flatMap Query.cells).length = n ∧
  (∀ x ∈ requests t, x ∈ qs.map (Query.answer k)) ∧
  (∀ x ∈ qs.map (Query.answer k), x ∈ requests t)

instance (t : Trial) (qs : List Query) (k n : Nat) : Decidable (Budget t qs k n) := by
  unfold Budget; infer_instance

structure Checked (r : Short16.Entry) (t : Trial) (qs : List Query) (n : Nat) : Prop where
  budget : Budget t qs (ant r.c.band).turns.length n
  measured : ∀ q ∈ qs, q.Measured r

theorem Checked.seen {r : Short16.Entry} {t : Trial} {qs : List Query} {n : Nat}
    (h : Checked r t qs n) :
    ∀ q ∈ t.probes, amount (plan r) q.site % (ant r.c.band).turns.length = q.before ∧
      amount (plan r) (move t.step q.offset q.site) % (ant r.c.band).turns.length = q.after := by
  intro q mem
  have one (a : Cell) (m : Nat) (ha : (a, m) ∈ requests t) :
      amount (plan r) a % (ant r.c.band).turns.length = m := by
    obtain ⟨g, hg, e⟩ := List.mem_map.mp (h.budget.2.2.2.1 _ ha)
    simp only [Query.answer, Prod.mk.injEq] at e
    rw [← e.1, ← e.2]
    exact (h.measured g hg).2.2.2
  exact ⟨one _ _ (List.mem_flatMap.mpr ⟨q, mem, by simp⟩),
         one _ _ (List.mem_flatMap.mpr ⟨q, mem, by simp⟩)⟩

end AtlasFrontier.ByLength
