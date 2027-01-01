import Short4000.Corners
import Short4000.Flexible
import Short4000.Profiles
import Short4000.RegionLRLLRLRLRLLLL
import Short4000.RegionLLRRRLRLRLLRLRLL
import Short4000.RegionLRRRRRLRRLLRLR
import Short4000.RegionLLRRLLRRRLRLL
import Short4000.RegionLLRLRLRRRLLRLR
import Short4000.RegionLLRLRLLLRRRLRLLL
import Short4000.RegionLLRLRLLLRLRLRRRR
import Short4000.RegionLRLRLRLRRLRLRRL

/-! An exact test at every lag, signed displacement and start for the
eight new blank paths. For fixed start, the successful multipliers
form an initial segment, possibly empty or unbounded. -/
namespace AtlasFrontier.Short4000
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure Short62
open Short3000 (Simultaneous)
open Short16 (Entry liftRecord)
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- Additional restrictions on the four walks where larger lags can
be obstructed after the first successful rectangle. -/
def Limit (c : Claim) (S m : Nat) :=
  (c.lag = 1070 → c.obs+2268 ≤ S ∨ m ≤ LRLLRLRLRLLLL.ceiling (S-c.obs)) ∧
  (c.lag = 1962 → c.obs+5850 ≤ S ∨ m ≤ LLRRRLRLRLLRLRLL.ceiling (S-c.obs)) ∧
  (c.lag = 148 → c.obs+8 ≤ S ∨ m ≤ LRRRRRLRRLLRLR.ceiling (S-c.obs)) ∧
  (c.lag = 228 → c.obs+451 ≤ S ∨ m ≤ LLRLRLLLRLRLRRRR.ceiling (S-c.obs))

def Law (c : Claim) := ∀ S q v, Good c.word S q v ↔
  c.atBox ≤ S ∧ 0 < q ∧ c.lag ∣ q ∧ v = scale c.drift (q/c.lag) ∧ Limit c S (q/c.lag)

theorem simple {c : Claim}
    (other : c.lag ≠ 1070 ∧ c.lag ≠ 1962 ∧ c.lag ≠ 148 ∧ c.lag ≠ 228)
    (s : Simultaneous c) : Law c := by
  intro S q v
  simp only [Limit,other.1,other.2.1,other.2.2.1,other.2.2.2,false_implies,and_true]
  exact s S q v

theorem law1070 : Law LRLLRLRLRLLLL.claim := by
  intro S q v
  have lag : LRLLRLRLRLLLL.claim.lag = 1070 := rfl
  simp [Limit,lag]
  exact LRLLRLRLRLLLL.spectrum S q v

theorem law1962 : Law LLRRRLRLRLLRLRLL.claim := by
  intro S q v
  have lag : LLRRRLRLRLLRLRLL.claim.lag = 1962 := rfl
  simp [Limit,lag]
  exact LLRRRLRLRLLRLRLL.spectrum S q v

theorem law148 : Law LRRRRRLRRLLRLR.claim := by
  intro S q v
  have lag : LRRRRRLRRLLRLR.claim.lag = 148 := rfl
  simp [Limit,lag]
  exact LRRRRRLRRLLRLR.spectrum S q v

theorem law228 : Law LLRLRLLLRLRLRRRR.claim := by
  intro S q v
  have lag : LLRLRLLLRLRLRRRR.claim.lag = 228 := rfl
  simp [Limit,lag]
  exact LLRLRLLLRLRLRRRR.spectrum S q v

structure Checked where
  row : Entry
  law : Law row.c

def table : List Checked := [
  ⟨liftRecord LRLLRLRLRLLLL.result,law1070⟩,
  ⟨liftRecord LLRRRLRLRLLRLRLL.result,law1962⟩,
  ⟨liftRecord LRRRRRLRRLLRLR.result,law148⟩,
  ⟨liftRecord LLRRLLRRRLRLL.result,simple (by decide) LLRRLLRRRLRLL.spectrum⟩,
  ⟨liftRecord LLRLRLRRRLLRLR.result,simple (by decide) LLRLRLRRRLLRLR.spectrum⟩,
  ⟨liftRecord LLRLRLLLRRRLRLLL.result,simple (by decide) LLRLRLLLRRRLRLLL.spectrum⟩,
  ⟨liftRecord LLRLRLLLRLRLRRRR.result,law228⟩,
  ⟨liftRecord LRLRLRLRRLRLRRL.result,simple (by decide) LRLRLRLRRLRLRRL.spectrum⟩]

theorem order : table.map Checked.row = more := by rfl

variable {r : Entry}

theorem spectrum (mem : r ∈ more) : Law r.c := by
  rw [← order] at mem
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
  exact e.law

def Power (r : Entry) (S m : Nat) := Good r.c.word S (r.c.lag*m) (scale r.c.drift m)

theorem powers (mem : r ∈ more) (S m : Nat) (hm : 0 < m) :
    Power r S m ↔ r.c.atBox ≤ S ∧ Limit r.c S m := by
  unfold Power
  rw [spectrum mem,Nat.mul_div_cancel_left m r.positive]
  exact ⟨fun h => ⟨h.1,h.2.2.2.2⟩,fun h =>
    ⟨h.1,Nat.mul_pos r.positive hm,⟨m,rfl⟩,rfl,h.2⟩⟩

/-- The smaller multiplier need not divide the larger. -/
theorem downward (mem : r ∈ more) {S m n : Nat} (hn : 0 < n) (le : n ≤ m)
    (yes : Power r S m) : Power r S n := by
  obtain ⟨lo,a,b,c,d⟩ := (powers mem S m (by omega)).mp yes
  exact (powers mem S n hn).mpr ⟨lo,
    fun eq => (a eq).imp_right (Nat.le_trans le),
    fun eq => (b eq).imp_right (Nat.le_trans le),
    fun eq => (c eq).imp_right (Nat.le_trans le),
    fun eq => (d eq).imp_right (Nat.le_trans le)⟩

theorem simultaneous (mem : r ∈ more) (S : Nat) :
    (∀ m, 0 < m → Power r S m) ↔
      r.c.atBox ≤ S ∧ (r.c.lag = 1070 → r.c.obs+2268 ≤ S) ∧
      (r.c.lag = 1962 → r.c.obs+5850 ≤ S) ∧ (r.c.lag = 148 → r.c.obs+8 ≤ S) ∧
      (r.c.lag = 228 → r.c.obs+451 ≤ S) := by
  constructor
  · intro all
    have special := fun m (hm : 0 < m) => (powers mem S m hm).mp (all m hm)
    exact ⟨(special 1 (by decide)).1,
      fun eq => ((special 35 (by decide)).2.1 eq).resolve_right
        (Nat.not_le.mpr (LRLLRLRLRLLLL.bounded _)),
      fun eq => ((special 10 (by decide)).2.2.1 eq).resolve_right
        (Nat.not_le.mpr (LLRRRLRLRLLRLRLL.bounded _)),
      fun eq => ((special 2 (by decide)).2.2.2.1 eq).resolve_right
        (Nat.not_le.mpr (LRRRRRLRRLLRLR.bounded _)),
      fun eq => ((special 9 (by decide)).2.2.2.2 eq).resolve_right
        (Nat.not_le.mpr (LLRLRLLLRLRLRRRR.bounded _))⟩
  · rintro ⟨lo,a,b,c,d⟩ m hm
    exact (powers mem S m hm).mpr ⟨lo,fun eq => Or.inl (a eq),fun eq => Or.inl (b eq),
      fun eq => Or.inl (c eq),fun eq => Or.inl (d eq)⟩

end AtlasFrontier.Short4000
