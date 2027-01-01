import GainSeventyTwo.Shared
import GainSixtyFour

/-! Join a record scan and a complete departure log. A recorded
exception is admissible only in a stage of length one, with that
time and cell checked against the opening snapshot. -/
namespace AtlasFrontier.GainSeventyTwo.LLRRLLR
open TurmiteInterop TurmiteInterop.SparseReplay GainForty.Records
open LastFailure.LLRRLLR (band)
open GainTwentyFour.Columns (w)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] walk

theorem admissible (t : Nat) (z : Cell) (left : z.1 ≤ -169)
    (ok : permitted t z = true) : Reported ledger (t+1) z := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with h|⟨_,e,mem,le,west,north⟩
  · omega
  exact ⟨e,mem,by omega,west,north⟩

def watched (i : Nat) (z : Cell) :=
  (z.1 ≤ -169 ∧ 90 ≤ z.2) ∨ (67108864 ≤ i ∧ z.1 = -168 ∧ 94 ≤ z.2)

structure Trail (f : Replay.Frame) (n : Nat) (b : Snapshot) : Prop where
  scan : Scan ledger (-169) w f n b
  history : ∀ i, i < n → ∀ z, watched i z → (pos w blank i = z ↔ (i,z) ∈ touches)

theorem checked67108864 : Trail grid0 67108864 at67108864 := by
  refine ⟨Scan.start GainSixtyFour.replay GainSixtyFour.coverage (by decide +kernel),?_⟩
  intro i lt z hz
  have past : touches.filter (fun e => decide (e.1 < 67108864)) =
      [(58337301,(-169,90))] := by decide +kernel
  have iff : (i,z) ∈ touches ↔ (i,z) = (58337301,(-169,90)) := by
    rw [← List.mem_singleton,← past,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,lt⟩,And.left⟩
  rw [iff]
  constructor
  · rintro rfl
    have eq : i = 58337301 := (GainSixtyFour.once lt).mp (hz.resolve_right (by omega))
    subst i
    exact Prod.ext rfl GainFiftySix.hit
  intro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact GainFiftySix.hit

def isolated (m n : Nat) (z : Cell) : Bool :=
  registered touches m (m+n) z &&
    touches.all (fun e => decide (e.1 = m → n = 1))

theorem Trail.extend {f : Replay.Frame} {m n : Nat} {a b : Snapshot}
    (prev : Trail f m a) (block : GuardedReplay.Guarded (permitted m) f w a b n)
    (seen : registered ledger m (m+n) a.cell = true) (ok : isolated m n a.cell = true) :
    Trail f (m+n) b := by
  refine ⟨prev.scan.extend block seen (admissible m),?_⟩
  intro i lt z hz
  by_cases old : i < m
  · exact prev.history i old z hz
  simp only [isolated,registered,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  constructor
  · intro eq
    have good := block.inside (i-m) (by omega)
    have aligned : pos w blank (m+(i-m)) = pos w (decode f a) (i-m) :=
      congrArg State.cell (prev.scan.reaches.resume _)
    rw [← aligned,show m+(i-m)=i by omega,eq] at good
    simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
      decide_eq_true_eq] at good
    unfold watched at hz
    rcases good with h|⟨h|⟨e,mem,rfl⟩,_⟩
    · omega
    · omega
    have one := ok.2 (m,z) mem rfl
    rw [show i=m by omega]
    exact mem
  intro mem
  have eq : (i,z) = (m,a.cell) := ok.1 _ mem (by exact Nat.le_of_not_lt old) lt
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact congrArg State.cell prev.scan.reaches.from_blank.1

theorem transported : pad.check at71175133 after71175133 = true := by decide +kernel

theorem first : Irredundant 75497472 (-169) ledger :=
  first_sound (by decide +kernel)

theorem counts : ledger.length = 192 ∧ ledger.Nodup ∧
    ledger.getLast? = some (71479979,(-180,71)) := by decide +kernel

end AtlasFrontier.GainSeventyTwo.LLRRLLR
