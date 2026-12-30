import GapTypes.Check

/-! Compress a solver into a small table valid for **every** lag multiplier
and start time. Each row describes one or more multipliers. Its first
failed interval includes all starts before the first success. -/
namespace AtlasFrontier.LastFailure.Diagonal
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false

/-- Multiplier range [lo,hi] with zero as an unbounded upper endpoint.
Failed intervals are half open and relative to the entrance. -/
structure Band where
  lo : Nat
  hi : Nat
  failed : List (Nat × Nat)

namespace Band
variable {a : Diagonal} {w : Word} {T p wait m i k K : Nat} {M : List Cell}
    {g : Profile} {plan : List Profile} {b : Band}

def Includes (b : Band) (m : Nat) := b.lo ≤ m ∧ (b.hi = 0 ∨ m ≤ b.hi)
def Free (b : Band) (i : Nat) := ∀ e ∈ b.failed, i < e.1 ∨ e.2 ≤ i

/-- If the multiplier is fixed, use the exact floor test. Otherwise one
mark in the initial box obstructs every larger box. A mark below the low
edge or strictly right of the first box and below every later one
cannot obstruct any multiplier in the range. Nor can a mark beyond
the extreme diagonal of the widest box. Translation preserves X - Y. -/
def test (b : Band) (a : Diagonal) (M : List Cell) (B : Panel) (k : Nat) (ok : Bool) :=
  if b.lo = b.hi then a.passes M B k b.lo == ok
  else
    let H := a.high B + k*a.u
    let L := a.low B + k*a.u
    if ok then
      M.all fun z => decide (a.Y z < L ∨ (b.hi ≠ 0 ∧
        (H + ((b.hi-1 : Nat) : Int)*a.u < a.X z ∧ a.Y z < L + b.lo*a.u ∨
         H + ((b.hi-1 : Nat) : Int)*a.u - L < a.X z - a.Y z)))
    else
      M.any fun z => decide (a.X z ≤ H + ((b.lo-1 : Nat) : Int)*a.u ∧ L ≤ a.Y z)

/-- Explicit positivity of lo excludes [0,∞) in the singleton branch. -/
theorem test_sound {B : Panel} {ok : Bool} (pos : 0 < a.u) (hm : 0 < m)
    (lo : 0 < b.lo) (h : b.Includes m) (check : b.test a M B k ok = true) :
    a.passes M B k m = ok := by
  obtain ⟨lb,ub⟩ := h
  unfold test at check
  split at check
  · rw [show m=b.lo by omega]
    simpa using check
  have nn := Int.le_of_lt pos
  cases ok
  · simp only [Bool.false_eq_true,ite_false,List.any_eq_true,decide_eq_true_eq] at check
    obtain ⟨z,mem,x,y⟩ := check
    simp only [passes,Bool.not_eq_false',List.any_eq_true,reaches_iff pos hm]
    refine ⟨z,mem,0,?_⟩
    have := Int.mul_le_mul_of_nonneg_right
      (show (((b.lo-1 : Nat) : Int)) ≤ ((m-1 : Nat) : Int) by omega) nn
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero]
    omega
  simp only [ite_true,List.all_eq_true,decide_eq_true_eq] at check
  simp only [passes,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,reaches_iff pos hm]
  rintro ⟨z,mem,j,x,y⟩
  have step := Int.mul_le_mul_of_nonneg_right (show (b.lo : Int) ≤ (m : Int) by omega) nn
  have pos' := Int.mul_nonneg (Int.natCast_nonneg m) nn
  have := Int.mul_nonneg (Int.natCast_nonneg j) pos'
  obtain small | ⟨finite,away⟩ := check _ mem
  · omega
  have upper := Int.mul_le_mul_of_nonneg_right
    (show ((m-1 : Nat) : Int) ≤ ((b.hi-1 : Nat) : Int) by omega) nn
  obtain ⟨right,low⟩ | diagonal := away
  case inr => omega
  cases j with
  | zero =>
    simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at x
    omega
  | succ j =>
    have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ ((j+1 : Nat) : Int) by omega) pos'
    rw [Int.one_mul] at this
    omega

def block (b : Band) (a : Diagonal) (M : List Cell) (p wait k : Nat) (g : Profile) :=
  let L := k*p+g.lo
  let R := k*p+g.stop
  decide (R ≤ wait) ||
    ((b.failed.all fun e => decide (R ≤ e.1 ∨ e.2 ≤ L)) && b.test a M g.box k true) ||
    ((b.failed.any fun e => decide (e.1 ≤ L ∧ R ≤ e.2)) && b.test a M g.box k false)

def check (b : Band) (a : Diagonal) (M : List Cell) (plan : List Profile)
    (p wait K : Nat) :=
  decide (0 < b.lo) && (b.failed.any fun e => decide (e.1 = 0 ∧ wait ≤ e.2)) &&
    (b.failed.all fun e => decide (e.2 ≤ K*p)) &&
    (plan.all fun g =>
      (M.all fun z => decide (a.Y z < a.low g.box + K*a.u)) &&
      (List.range K).all fun k => b.block a M p wait k g)

/-- The arithmetic check belongs to a single side. It needs only the
current profile and its residue, so two sides can share the same plan. -/
theorem on_profile (pos : 0 < a.u) (hm : 0 < m)
    (inRange : b.Includes m) (proof : b.check a M plan p wait K = true)
    (inPlan : g ∈ plan) (past : wait ≤ i)
    (le : k*p+g.lo ≤ i) (lt : i < k*p+g.stop) :
    a.passes M g.box k m = true ↔ b.Free i := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq] at proof
  obtain ⟨⟨⟨lo,_⟩,bound⟩,blocks⟩ := proof
  obtain ⟨high,all⟩ := blocks _ inPlan
  by_cases large : K ≤ k
  · refine iff_of_true ?_ ?_
    · simp only [passes,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,reaches_iff pos hm]
      rintro ⟨z,hz,j,_,hy⟩
      have short := high _ hz
      have := Int.mul_le_mul_of_nonneg_right (show (K : Int) ≤ (k : Int) by omega) (Int.le_of_lt pos)
      have skip := Int.mul_nonneg (Int.natCast_nonneg j)
        (Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt pos))
      omega
    intro f hf
    have := bound _ hf
    have := Nat.mul_le_mul_right p large
    omega
  have blockOK := all k (by omega)
  simp only [block,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at blockOK
  rcases blockOK with (earlier | ⟨free,ok⟩) | ⟨⟨f,hf,a1,a2⟩,bad⟩
  · omega
  · refine iff_of_true (test_sound pos hm lo inRange ok) ?_
    intro f hf
    have := free _ hf
    omega
  rw [test_sound pos hm lo inRange bad]
  exact iff_of_false (by decide) (fun h => by have := h _ hf; omega)

theorem sound (s : a.Solver w T wait p M plan) (hm : 0 < m)
    (inRange : b.Includes m) (proof : b.check a M plan p wait K = true) (i : Nat) :
    Good w (T+i) (p*m) (scale a.d m) ↔ b.Free i := by
  have origin := proof
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq] at proof
  obtain ⟨⟨⟨lo,⟨e,mem,zero,late⟩⟩,bound⟩,blocks⟩ := proof
  by_cases early : i < wait
  · refine iff_of_false ?_ (fun h => ?_)
    · intro yes
      have := s.early _ ⟨_,_,yes⟩
      omega
    · have := h _ mem
      omega
  have hp := s.phase.positive
  let k := i/p
  let r := i%p
  obtain ⟨g,inPlan,left,right⟩ := s.cover _ (Nat.mod_lt i hp)
  have div : r+p*k = i := Nat.mod_add_div _ _
  have eq : T+r+p*k = T+i := by omega
  have exactTest : Good w (T+i) (p*m) (scale a.d m) ↔ a.passes M g.box k m = true := by
    rw [← eq]
    exact s.tail.passes_iff s.boundary (by omega) hm (s.hulls g inPlan _ left right)
  rw [exactTest]
  have lt : i < k*p+g.stop := by rw [Nat.mul_comm k]; omega
  have le : k*p+g.lo ≤ i := by rw [Nat.mul_comm k]; omega
  exact on_profile s.tail.pos hm inRange origin inPlan (by omega) le lt

end Band

def accepts (table : List Band) (m i : Nat) := ∃ b ∈ table, b.Includes m ∧ b.Free i

theorem Solver.table {a : Diagonal} {w : Word} {T p wait m K : Nat}
    {M : List Cell} {plan : List Profile} {rows : List Band}
    (s : a.Solver w T wait p M plan)
    (hm : 0 < m) (cover : ∃ b ∈ rows, b.Includes m)
    (ok : (rows.all fun b => b.check a M plan p wait K) = true) (i : Nat) :
    Good w (T+i) (p*m) (scale a.d m) ↔ accepts rows m i := by
  have checked := List.all_eq_true.mp ok
  constructor
  · obtain ⟨b,mem,h⟩ := cover
    exact fun yes => ⟨b,mem,h,(Band.sound s hm h (checked _ mem) i).mp yes⟩
  rintro ⟨b,mem,h,free⟩
  exact (Band.sound s hm h (checked _ mem) i).mpr free

end AtlasFrontier.LastFailure.Diagonal
