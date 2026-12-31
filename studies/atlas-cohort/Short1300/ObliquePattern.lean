import Short1300.Mask
import Short1300.ObliqueCount

/-! On the line 13x − 4y = 165 only one in every six sites is forced. -/
namespace AtlasFrontier.Short1300.Oblique
open TurmiteInterop TurmiteInterop.Itinerary Mask
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def Law := ∀ z : Cell, 216 ≤ z.1 →
  (Fixed word z ↔ driftKey (24,78) z ∈ marked 9 table)

theorem residue : ∀ j : Fin 6,
    ((1+4*(j.val:Int),-38+13*(j.val:Int)) : Cell) ∈ marked 9 table ↔ j.val = 4 :=
  by decide +kernel

def witness (K : Nat) : Cell := (233+24*(K:Int),716+78*(K:Int))

theorem ray (law : Law) (K n : Nat) :
    Fixed word (move (4,13) n (witness K)) ↔ 6 ∣ n := by
  let j : Fin 6 := ⟨(n+4)%6,by omega⟩
  have high : 216 ≤ (move (4,13) n (witness K)).1 := by
    simp only [move,shift,scale,witness]
    omega
  have key : driftKey (24,78) (move (4,13) n (witness K)) =
      (1+4*(j.val:Int),-38+13*(j.val:Int)) := by
    simp only [move,shift,scale,witness,driftKey,copyIndex,j,
      show ¬ ((24:Int) = 0) by decide,ite_false,Prod.mk.injEq]
    constructor <;> omega
  rw [law _ high,key,residue j]
  change (n+4)%6 = 4 ↔ 6 ∣ n
  omega

theorem period_of (law : Law) (n : Nat) :
    Period word (4,13) n ↔ 6 ∣ n := by
  apply exact_period
  · refine ⟨216,fun z late => ?_⟩
    have h : 216 ≤ z.1 := late
    have h' : 216 ≤ (move (4,13) 6 z).1 := beyond_move late 6
    rw [law z h,law _ h']
    have eq : move (4,13) 6 z = shift (scale (24,78) 1) z := rfl
    rw [eq,driftKey_shift (by decide : ((24,78):Cell) ≠ (0,0))]
  intro N
  refine ⟨witness N,?_,fun k same => (ray law N k).mp (same.mp ?_)⟩
  · change (N:Int) ≤ 233+24*(N:Int)
    omega
  simpa [move,shift,scale] using (ray law N 0).mpr (by decide)

end AtlasFrontier.Short1300.Oblique
