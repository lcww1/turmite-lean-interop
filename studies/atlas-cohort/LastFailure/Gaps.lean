import LastFailure.Blank
import LastFailure.Many

/-! Count interruptions by looking only at adjacent threshold heights.
A gap is indexed by the first failure immediately after a success. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

/-- A bounded interruption on the tail beginning at T, excluding any initial wait. -/
def Gap (P : Nat → Prop) (T S : Nat) : Prop :=
  (∃ n, S = T+n+1 ∧ P (T+n)) ∧ ¬ P S ∧ ∃ u, S < u ∧ P u

namespace Gaps
variable {P : Nat → Prop} {T p : Nat} {h : Nat → Nat}

def Heights (P : Nat → Prop) (T p : Nat) (h : Nat → Nat) :=
  ∀ r, r < p → ∀ k, P (T+r+p*k) ↔ h r ≤ k

/-- At the seam, crossing from residue p-1 to 0 already advances one cycle. -/
def next (h : Nat → Nat) (p r : Nat) :=
  if r+1 < p then h (r+1) else h 0 - 1

def rises (h : Nat → Nat) (p r : Nat) := next h p r - h r

def count (h : Nat → Nat) (p : Nat) :=
  ((List.range p).map (rises h p)).sum

/-- Absolute clocks, grouped by the preceding residue, not chronological order. -/
def starts (h : Nat → Nat) (T p : Nat) :=
  (List.range p).flatMap fun r =>
    (List.range (rises h p r)).map fun j => T+r+p*(h r+j)+1

theorem length : (starts h T p).length = count h p := by
  simp [starts,List.length_flatMap,count]

theorem unique (hp : 0 < p) : (starts h T p).Nodup := by
  rw [starts,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro r _
    apply List.pairwise_map.mpr
    refine (List.nodup_range (n := rises h p r)).imp ?_
    intro a b ne e
    have eq : p*(h r+a) = p*(h r+b) := by omega
    exact ne (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp eq))
  refine (List.nodup_range (n := p)).imp_of_mem ?_
  intro r s mr ms ne x mx y my e
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp my
  have same : r+p*(h r+a) = s+p*(h s+b) := by omega
  have q := congrArg (· % p) same
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (List.mem_range.mp mr),Nat.mod_eq_of_lt (List.mem_range.mp ms)] at q
  exact ne q

theorem after (hp : 0 < p) (law : Heights P T p h) (r : Nat) (hr : r < p) (k : Nat) :
    P (T+r+p*k+1) ↔ next h p r ≤ k := by
  unfold next
  split
  · rename_i lt
    rw [show T+r+p*k+1 = T+(r+1)+p*k by omega,law _ lt]
  · rw [show T+r+p*k+1 = T+0+p*(k+1) by rw [Nat.mul_succ]; omega,law _ hp]
    omega

theorem spec (hp : 0 < p) (law : Heights P T p h) (S : Nat) :
    S ∈ starts h T p ↔ Gap P T S := by
  simp only [starts,List.mem_flatMap,List.mem_range,List.mem_map,rises]
  constructor
  · rintro ⟨r,hr,j,hj,rfl⟩
    let k := h r+j
    refine ⟨⟨r+p*k,by simp [k,Nat.add_assoc],?_⟩,?_,?_⟩
    · rw [← Nat.add_assoc,law r hr]
      exact Nat.le_add_right _ _
    · rw [after hp law r hr]; omega
    · refine ⟨T+r+p*(k+next h p r+1)+1,?_,(after hp law r hr _).mpr (by omega)⟩
      have lt := Nat.mul_lt_mul_of_pos_left (show h r+j < k+next h p r+1 by unfold k;omega) hp
      omega
  rintro ⟨⟨n,rfl,yes⟩,no,_⟩
  let r := n%p
  let k := n/p
  have id : T+n = T+r+p*k := by rw [Nat.add_assoc,Nat.mod_add_div]
  have hr : r < p := Nat.mod_lt _ hp
  rw [id,law _ hr] at yes
  rw [id,after hp law _ hr] at no
  refine ⟨r,hr,k-h r,by omega,?_⟩
  rw [Nat.add_sub_of_le yes,id]

end Gaps

def threshold (rows : List Row) (r : Nat) :=
  match rows.find? (fun a => decide (a.lo ≤ r ∧ r < a.stop)) with
  | none => 0
  | some a => a.cycles

theorem Correct.heights {w : Word} {T p : Nat} {d : Cell} {rows : List Row}
    (c : Correct w T p d rows) :
    Gaps.Heights (fun s => Good w s p d) T p (threshold rows) := by
  intro r hr k
  unfold threshold
  split
  · rename_i none
    obtain ⟨a,m,yes⟩ := c.cover r hr
    exact False.elim (List.find?_eq_none.mp none a m (decide_eq_true yes))
  · rename_i a some
    have mem := List.find?_some some
    obtain ⟨lo,hi⟩ := of_decide_eq_true mem
    exact (c.valid a (List.mem_of_find?_eq_some some)).2.2 _ lo hi _

namespace LLRL
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem two : Gaps.starts (threshold rows) 256241 384 = [256318,256702] ∧
    Gaps.count (threshold rows) 384 = 2 := by decide +kernel

theorem gaps (S : Nat) : Gap (fun s => Good band.word s 384 (4,4)) 256241 S ↔
    S = 256318 ∨ S = 256702 := by
  rw [← Gaps.spec schedule.positive schedule.heights,two.1]
  simp

end LLRL

namespace Seed
def firstCycle (n r : Nat) := if 13 ≤ r ∧ r ≤ 16 then n+1 else 0

theorem heights (n : Nat) (hn : 0 < n) :
    Gaps.Heights (fun s => ∃ W, Test (seeded n) s 18 (-1,-1) W) 39 18 (firstCycle n) := by
  intro r hr k
  dsimp only
  rw [gaps n hn r k hr,firstCycle]
  split <;> omega

theorem count (n : Nat) : Gaps.count (firstCycle n) 18 = n+1 := by
  rw [Gaps.count,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] by decide]
  simp [List.sum_cons,Gaps.rises,Gaps.next,firstCycle]

/-- Exactly n+1 distinct gap starts in the actual seeded walk. -/
theorem interruptions (n : Nat) (hn : 0 < n) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length = n+1 ∧
      ∀ S, S ∈ xs ↔ Gap (fun s => ∃ W, Test (seeded n) s 18 (-1,-1) W) 39 S :=
  ⟨Gaps.starts (firstCycle n) 39 18,Gaps.unique (by decide),Gaps.length.trans (count n),
    Gaps.spec (by decide) (heights n hn)⟩

end Seed
end AtlasFrontier.LastFailure
