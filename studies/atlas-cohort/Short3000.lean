import Short3000.Flexible
import Short3000.Profiles
import Short3000.Neighbour
import Short3000.Exceptional
import Short3000.RegionLLRRRRLRLLLLR
import Short3000.RegionLLRLRLLRRLLLLRLL
import Short3000.RegionLRLRRLLLRLLLRRL
import Short3000.RegionLLRLLLLRLLRRRRRL
import Short3000.RegionLRRLRLLLRRRLLLRR
import Short3000.RegionLRLRRLRRRLRRL
import Short3000.RegionLLRRLRLLLLRR
import Short3000.RegionLLRRRLRLRRLLLLLR
import Short3000.RegionLRRLLRLRLLLLLLRL
import Short3000.RegionLLRRLLRLLLRRRRRR
import Short3000.RegionLLRRRRLRLLLRRLRR

/-! All lags, all signed displacements and all start times for the thirteen
new blank paths. At a fixed start, the successful positive multipliers
form an initial segment, possibly empty or unbounded. -/
namespace AtlasFrontier.Short3000
open TurmiteLean TurmiteLean.Highways.Frontier LastFailure Short62
open Short16 (Entry liftRecord)
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

/-- Only the lag-224 path needs the extra bound. -/
def Limit (c : Claim) (S m : Nat) :=
  c.lag = 224 → c.obs+2409 ≤ S ∨ m ≤ LLRLRRLRLLLRR.ceiling (S-c.obs)

def Law (c : Claim) := ∀ S q v, Good c.word S q v ↔
  c.atBox ≤ S ∧ 0 < q ∧ c.lag ∣ q ∧ v = scale c.drift (q/c.lag) ∧ Limit c S (q/c.lag)

theorem simple {c : Claim} (other : c.lag ≠ 224) (s : Simultaneous c) : Law c := by
  intro S q v
  simp only [Limit,other,false_implies,and_true]
  exact s S q v

theorem marked : Law LLRLRRLRLLLRR.claim := by
  intro S q v
  have eq : LLRLRRLRLLLRR.claim.lag = 224 := rfl
  simp only [Limit,eq_self,eq,true_implies]
  exact LLRLRRLRLLLRR.spectrum S q v

structure Checked where
  row : Entry
  law : Law row.c

def table : List Checked := [
  ⟨liftRecord LLRRRRLRLLLLR.result,simple (by decide) LLRRRRLRLLLLR.spectrum⟩,
  ⟨liftRecord LLRLRLLRRLLLLRLL.result,simple (by decide) LLRLRLLRRLLLLRLL.spectrum⟩,
  ⟨liftRecord LRLRRLLLRLLLRRL.result,simple (by decide) LRLRRLLLRLLLRRL.spectrum⟩,
  ⟨liftRecord LLRLLLLRLLRRRRRL.result,simple (by decide) LLRLLLLRLLRRRRRL.spectrum⟩,
  ⟨liftRecord LRRLRLLLRRRLLLRR.result,simple (by decide) LRRLRLLLRRRLLLRR.spectrum⟩,
  ⟨liftRecord LRLRRLRRRLRRL.result,simple (by decide) LRLRRLRRRLRRL.spectrum⟩,
  ⟨liftRecord LLRRLRLLLLRR.result,simple (by decide) LLRRLRLLLLRR.spectrum⟩,
  ⟨liftRecord LLRRRLRLRRLLLLLR.result,simple (by decide) LLRRRLRLRRLLLLLR.spectrum⟩,
  ⟨liftRecord LRRLLRLRLLLLLLRL.result,simple (by decide) LRRLLRLRLLLLLLRL.spectrum⟩,
  ⟨liftRecord LLRLRRLRLLLRR.result,marked⟩,
  ⟨liftRecord LLRRLLRLLLRRRRRR.result,simple (by decide) LLRRLLRLLLRRRRRR.spectrum⟩,
  ⟨liftRecord LLRLRLLLLRLRRR.result,simple (by decide) LLRLRLLLLRLRRR.spectrum⟩,
  ⟨liftRecord LLRRRRLRLLLRRLRR.result,simple (by decide) LLRRRRLRLLLRRLRR.spectrum⟩]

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

/-- No assumption of divisibility between the two multipliers. -/
theorem downward (mem : r ∈ more) {S m n : Nat} (hn : 0 < n) (le : n ≤ m)
    (yes : Power r S m) : Power r S n := by
  obtain ⟨lo,p⟩ := (powers mem S m (by omega)).mp yes
  exact (powers mem S n hn).mpr ⟨lo,fun eq =>
    (p eq).imp_right (fun h => Nat.le_trans le h)⟩

theorem simultaneous (mem : r ∈ more) (S : Nat) :
    (∀ m, 0 < m → Power r S m) ↔
      r.c.atBox ≤ S ∧ (r.c.lag = 224 → r.c.obs+2409 ≤ S) := by
  constructor
  · intro all
    obtain ⟨a,b⟩ := (powers mem S 27 (by decide)).mp (all _ (by decide))
    exact ⟨a,fun eq => (b eq).resolve_right (Nat.not_le.mpr (LLRLRRLRLLLRR.bounded _))⟩
  · rintro ⟨a,b⟩ m hm
    exact (powers mem S m hm).mpr ⟨a,fun eq => Or.inl (b eq)⟩

theorem late_walk :
    (more.filter fun r => r.c.lag == 224) = [liftRecord LLRLRRLRLLLRR.result] := by rfl

end AtlasFrontier.Short3000
