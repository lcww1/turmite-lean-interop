import GainFinish.Shared
import GainSeventyTwo

/-! The unguarded stages last one move and must start at a logged
time and cell. Every other departure avoids the whole test region. -/
namespace AtlasFrontier.GainFinish.LLRRLLR
open TurmiteInterop TurmiteInterop.SparseReplay GainForty.Records
open GainTwentyFour.Columns (w allow tests)
open GainTwentyFour (Permitted)
open GainSeventyTwo (saved)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
attribute [local irreducible] walk

def watched (z : Cell) :=
  (z.1 ≤ -169 ∧ 90 ≤ z.2) ∨ (z.1 = -168 ∧ 94 ≤ z.2 ∧ z.2 ≤ 99)

instance (z : Cell) : Decidable (watched z) := by unfold watched; infer_instance

structure Trail (f : Replay.Frame) (n : Nat) (b : Snapshot) : Prop where
  reaches : Segment f w initial b (75497472+n)
  history : ∀ i, i < n → ∀ z, watched z → (pos w saved i = z ↔ (i,z) ∈ touches)

theorem checked75497472 : Trail grid0 0 at75497472 :=
  ⟨GainSeventyTwo.replay,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

def isolated (active : Bool) (m n : Nat) (z : Cell) : Bool :=
  registered touches m (m+n) z &&
    decide (active = true → n = 1 ∧ (m,z) ∈ touches)

variable {f : Replay.Frame} {m n : Nat} {a b : Snapshot}

/-- Closed on the left, open on the right, even for one-move stages. -/
theorem Trail.extend {active : Bool} (prev : Trail f m a)
    (block : GuardedReplay.Guarded (permitted active) f w a b n)
    (ok : isolated active m n a.cell = true) : Trail f (m+n) b := by
  refine ⟨by rw [← Nat.add_assoc]; exact prev.reaches.append block.segment,?_⟩
  intro i lt z hz
  by_cases old : i < m
  · exact prev.history i old z hz
  have pose : pos w saved m = a.cell :=
    congrArg State.cell ((GainSeventyTwo.replay.resume m).symm.trans prev.reaches.from_blank.1)
  simp only [isolated,registered,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro eq
    have good := block.inside (i-m) (by omega)
    have aligned : pos w saved (m+(i-m)) = pos w (decode f a) (i-m) := by
      apply congrArg State.cell
      rw [← GainSeventyTwo.replay.resume,← Nat.add_assoc]
      exact prev.reaches.resume _
    rw [← aligned,show m+(i-m)=i by omega,eq] at good
    simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
    have on := good.resolve_left (by unfold watched at hz; omega)
    obtain ⟨one,mem⟩ := ok.2 on
    rw [show i=m by omega] at eq ⊢
    rw [← eq,pose]
    exact mem
  intro mem
  have eq : (i,z) = (m,a.cell) := ok.1 _ mem (by exact Nat.le_of_not_lt old) lt
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact pose

theorem transported : pad.check at78026023 after78026023 = true := by decide +kernel

theorem Trail.lift (prev : Trail grid0 n a) (ok : pad.check a b = true) : Trail grid n b :=
  ⟨Continue.Padding.lift_segment prev.reaches ok,prev.history⟩

theorem unique : touches.Nodup ∧ touches.length = 194 ∧
    (touches.all fun e => decide (e.1 < 5171541 ∧ e.2 ∈ tests) && allow e.2) = true :=
  by decide +kernel

theorem Trail.guarded (a : Trail f n b) : Permitted saved n := by
  intro i lt
  by_cases nw : (pos w saved i).1 ≤ -169 ∧ 90 ≤ (pos w saved i).2
  · have mem := (a.history i lt _ (Or.inl nw)).mp rfl
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp unique.2.2 _ mem)).2
  simp only [allow,decide_eq_true_eq]
  omega

theorem Trail.probes (a : Trail f n b) {i : Nat} (lt : i < n) {z : Cell} (hz : z ∈ tests) :
    pos w saved i = z ↔ (i,z) ∈ touches := by
  have all : tests.all (fun p => decide (watched p)) = true := by decide +kernel
  exact a.history i lt z (of_decide_eq_true (List.all_eq_true.mp all _ hz))

end AtlasFrontier.GainFinish.LLRRLLR
