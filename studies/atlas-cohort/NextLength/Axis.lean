import NextLength.Interval

/-! The west and south axes share one cost calculation. Coordinates
increase from the low edge of the hull, opposite to either walk. -/
namespace AtlasFrontier.NextLength
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
open TurmiteLean.Highways.Frontier (Panel)
open ByLength
set_option autoImplicit false
set_option maxHeartbeats 3200000

inductive Axis where
  | west
  | south

namespace Axis

def along : Axis → Cell → Int
  | west, z => z.1
  | south, z => z.2

def across : Axis → Cell → Int
  | west, z => z.2
  | south, z => z.1

def line : Axis → Int → Int → Cell
  | west, y, i => (i,y)
  | south, x, i => (x,i)

def extent : Axis → Panel → Nat
  | west, B => B.width
  | south, B => B.height

def low (ax : Axis) (B : Panel) := ax.along (B.west,B.south)
def vector (ax : Axis) (m : Int) := ax.line 0 (-m)

variable (ax : Axis)

theorem along_line (c i : Int) : ax.along (ax.line c i) = i := by cases ax <;> rfl
theorem across_line (c i : Int) : ax.across (ax.line c i) = c := by cases ax <;> rfl
theorem injective (c : Int) : ∀ i j, ax.line c i = ax.line c j → i = j := by
  intro i j e
  simpa only [along_line] using congrArg ax.along e

theorem axis_move (z : Cell) (k : Nat) :
    ax.along (move (ax.vector 1) k z) = ax.along z - k ∧
    ax.across (move (ax.vector 1) k z) = ax.across z := by
  cases ax <;> simp [move,vector,line,along,across,scale,shift] <;> omega

theorem same_key {d : Int} (pos : 0 < d) (x y : Cell) :
    driftKey (ax.vector d) x = driftKey (ax.vector d) y ↔
      ax.across x = ax.across y ∧ d ∣ ax.along x - ax.along y := by
  have reduced (z : Cell) :
      driftKey (ax.vector d) z = ax.line (ax.across z) (ax.along z % d) := by
    have nz : -d ≠ 0 := by omega
    have x := Int.emod_add_mul_ediv z.1 d
    have y := Int.emod_add_mul_ediv z.2 d
    cases ax <;> simp [vector,line,across,along,driftKey,copyIndex,nz,Int.ediv_neg] <;>
      rw [Int.mul_comm, Int.neg_mul_neg] <;> omega
  rw [reduced,reduced,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  cases ax <;> simp [line,and_comm]

/-- A complete class cover contains every point of its residue along
the line through a known departure. -/
theorem contains {r : Short16.Entry} {d : Int} {q : Query} {z : Cell}
    (drift : r.c.drift = ax.vector d) (pos : 0 < d) (test : q.Measured r)
    (inside : r.box.Inside z) (same : ax.across q.label = ax.across z)
    (i : Int) (lower : ax.low r.box ≤ i)
    (upper : i < ax.low r.box + ax.extent r.box)
    (div : d ∣ i - ax.along q.label) :
    ax.line (ax.across z) i ∈ q.cells := by
  rw [test.1 _,drift,ax.same_key pos,along_line,across_line]
  refine ⟨?_,same.symm,div⟩
  cases ax <;> simp only [Panel.Inside,low,extent,line,along,across] at inside lower upper ⊢ <;>
    omega

theorem width_fit (B : Panel) (d : Nat) :
    ((ax.extent B / d : Nat) : Int) * d ≤ ax.low B + ax.extent B - ax.low B := by
  have := Nat.div_mul_le_self (ax.extent B) d
  rw [← Int.natCast_mul]
  omega

/-- Every tested divisor h forces two nonempty classes on the same
row or column when the hull spans at least one full displacement.
At a half shift their union is charged as one class modulo h. -/
theorem charge {r : Short16.Entry} {t : Trial} {qs : List Query} {n d h p : Nat}
    (ok : Checked r t qs n) (enough : Sample418.enough p t = true)
    (step : t.step = ax.vector 1) (size : t.span = d) (drift : r.c.drift = ax.vector d)
    (small : h < d) (div : h ∣ d) (mass : d ∣ h*p) :
    ∃ a ∈ qs, ∃ b ∈ qs,
      ax.extent r.box / d ≤ a.cells.length ∧ ax.extent r.box / d ≤ b.cells.length ∧
      (h : Int) ∣ ax.along b.label - ax.along a.label ∧
      (¬ (d : Int) ∣ ax.along b.label - ax.along a.label) ∧
      (d = h*2 → ax.extent r.box / h ≤ n) := by
  obtain ⟨a,b,k,i,left,right,dv,eq,hi,key,cost,ha,hb,ne⟩ :=
    ok.required (h := h) enough (by rw [size]; exact small)
      (by rw [size]; exact div) (by rw [size]; exact mass)
  have pos : 0 < (d : Int) := by omega
  have point : r.box.Inside (site r i) := r.tight.cover i hi
  rw [drift,ax.same_key pos,ax.same_key pos] at key
  rw [ne_eq,drift,ax.same_key pos] at ne
  rw [step] at eq
  have lineEq : ax.across b.label = ax.across a.label := by rw [eq,(ax.axis_move _ _).2]
  have first : ax.across a.label = ax.across (site r i) := by omega
  have last := lineEq.trans first
  have sep : (h : Int) ∣ ax.along b.label - ax.along a.label := by
    rw [eq,(ax.axis_move _ _).1]
    obtain ⟨m,rfl⟩ := dv
    refine ⟨-(m : Int),?_⟩
    rw [Int.mul_neg,Int.natCast_mul]
    omega
  have mismatch : ¬ (d : Int) ∣ ax.along b.label - ax.along a.label := by
    intro e
    apply ne
    exact ⟨lineEq.symm,by rw [← Int.neg_sub]; exact Int.dvd_neg.mpr e⟩
  have coverA := ax.contains drift pos left point first
  have coverB := ax.contains drift pos right point last
  refine ⟨a,ha,b,hb,interval_bound _ (ax.injective _) pos _ (ax.width_fit _ d) coverA,
    interval_bound _ (ax.injective _) pos _ (ax.width_fit _ d) coverB,sep,mismatch,?_⟩
  intro half
  have twice : (h : Int)*2 = d := by omega
  rw [← twice] at coverA coverB mismatch
  exact Nat.le_trans (half_bound _ (ax.injective _) (by omega : 0 < (h : Int)) _
    (ax.width_fit _ h) sep mismatch coverA coverB) cost

end Axis
end AtlasFrontier.NextLength
