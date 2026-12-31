import Short1300.Mask
import Short1300.DiagonalCount

/-! The diagonal case factors as three 20-column blocks, even with
multiplicities. The exceptional residue on x + y = 60 proves minimality. -/
namespace AtlasFrontier.Short1300.Diagonal
open TurmiteInterop TurmiteInterop.Itinerary Short700.Packets Mask
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def Law := ∀ z : Cell, z.1 ≤ -241 →
  (Fixed word z ↔ driftKey (-60,60) z ∈ marked 6 table)

def third := table.take 419
def plus (d : Int) (k : Cell) : Cell := (k.1+d,k.2-d)
def translate (d : Int) (r : Row) : Row := (plus d r.1,r.2)

theorem copies : table = third ++ third.map (translate 20) ++ third.map (translate 40) :=
  by decide +kernel

def unitSize : Nat := 7^9 * 6^9 * 5^19 * 4^21 * 3^5

theorem cube : total = unitSize^3 ∧ 10^42 ≤ unitSize ∧ unitSize < 10^43 :=
  by decide +kernel

def keys20 := marked 6 third

/-- The table factors into three equal lists after translating cells.
The multiplicity is kept as part of the row. -/
theorem reduced (k : Cell) (kl : 0 ≤ k.1) (ku : k.1 < 60) (j : Nat) :
    (k,j) ∈ table ↔ ((k.1%20,k.2+k.1-k.1%20),j) ∈ third := by
  have bound20 (r) (h : r ∈ third) : 0 ≤ r.1.1 ∧ r.1.1 < 20 := by
    have ok : (third.all fun a => decide (0 ≤ a.1.1 ∧ a.1.1 < 20)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok r h)
  rw [copies,List.mem_append,List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · have b : 0 ≤ k.1 ∧ k.1 < 20 := bound20 _ h
      have eq : (k.1%20,k.2+k.1-k.1%20) = k := Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [eq]
      exact h
    · obtain ⟨⟨r,n⟩,hr,eq⟩ := List.mem_map.mp h
      have b : 0 ≤ r.1 ∧ r.1 < 20 := bound20 _ hr
      simp only [translate,Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      have e : ((plus 20 r).1%20,(plus 20 r).2+(plus 20 r).1-(plus 20 r).1%20) = r := by
        apply Prod.ext <;> dsimp [plus] <;> omega
      rw [e]
      exact hr
    obtain ⟨⟨r,n⟩,hr,eq⟩ := List.mem_map.mp h
    have b : 0 ≤ r.1 ∧ r.1 < 20 := bound20 _ hr
    simp only [translate,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl⟩
    have e : ((plus 40 r).1%20,(plus 40 r).2+(plus 40 r).1-(plus 40 r).1%20) = r := by
      apply Prod.ext <;> dsimp [plus] <;> omega
    rw [e]
    exact hr
  intro h
  by_cases left : k.1 < 20
  · have eq : (k.1%20,k.2+k.1-k.1%20) = k := Prod.ext (by dsimp; omega) (by dsimp; omega)
    rw [eq] at h
    exact .inl (.inl h)
  by_cases mid : k.1 < 40
  · refine .inl (.inr (List.mem_map.mpr ⟨_,h,?_⟩))
    simp only [translate,Prod.mk.injEq,and_true]
    apply Prod.ext <;> dsimp [plus] <;> omega
  refine .inr (List.mem_map.mpr ⟨_,h,?_⟩)
  simp only [translate,Prod.mk.injEq,and_true]
  apply Prod.ext <;> dsimp [plus] <;> omega

theorem address (x y : Int) (j : Nat) :
    (driftKey (-60,60) (x,y),j) ∈ table ↔ ((x%20,y+x-x%20),j) ∈ third := by
  let k := driftKey (-60,60) (x,y)
  have spec : 0 ≤ k.1 ∧ k.1 < 60 ∧
      (k.1%20,k.2+k.1-k.1%20) = (x%20,y+x-x%20) := by
    simp only [k,driftKey,copyIndex,show ¬ ((-60:Int)=0) by decide,ite_false,
      Int.ediv_neg,Prod.mk.injEq]
    exact ⟨by omega,by omega,by omega,by omega⟩
  rw [reduced k spec.1 spec.2.1,spec.2.2]

theorem reduce (law : Law) (x y : Int) (h : x ≤ -241) :
    Fixed word (x,y) ↔ (x%20,y+x-x%20) ∈ keys20 := by
  rw [law _ h]
  simp only [keys20,marked_iff,address]

theorem invariant (z : Cell) (j k : Nat) :
    (driftKey (-60,60) z,j) ∈ table ↔
      (driftKey (-60,60) (move (-1,1) (20*k) z),j) ∈ table := by
  obtain ⟨x,y⟩ := z
  have eq : move (-1,1) (20*k) (x,y) = (x-20*k,y+20*k) := by
    simp only [move,shift,scale,Prod.mk.injEq]
    constructor <;> omega
  have key : ((x-20*k)%20,y+20*k+(x-20*k)-(x-20*k)%20) = (x%20,y+x-x%20) := by
    rw [Prod.mk.injEq]
    constructor <;> omega
  rw [eq,address,address,key]

theorem residue : ∀ i : Fin 20,
    (((i.val:Int),60-(i.val:Int)) : Cell) ∈ keys20 ↔ i.val ≠ 0 := by decide +kernel

theorem line (law : Law) (x : Int) (h : x ≤ -241) :
    Fixed word (x,60-x) ↔ x%20 ≠ 0 := by
  let i : Fin 20 := ⟨(x%20).toNat,by omega⟩
  have eq : (x%20,60-x+x-x%20) = ((i.val:Int),60-(i.val:Int)) := by
    simp only [i,Prod.mk.injEq]
    constructor <;> omega
  rw [reduce law _ _ h,eq,residue i]
  change (x%20).toNat ≠ 0 ↔ _
  omega

theorem period_of (law : Law) (n : Nat) :
    Period word (-1,1) n ↔ 20 ∣ n := by
  apply exact_period
  · refine ⟨241,?_⟩
    rintro ⟨x,y⟩ late
    have h : x ≤ -241 := late
    have eq : move (-1,1) 20 (x,y) = (x-20,y+20) := by
      simp only [move,shift,scale,Prod.mk.injEq]
      constructor <;> omega
    have key : ((x-20)%20,y+20+(x-20)-(x-20)%20) = (x%20,y+x-x%20) := by
      rw [Prod.mk.injEq]
      constructor <;> omega
    rw [eq,reduce law _ _ h,reduce law _ _ (by omega),key]
  intro N
  let x := -300-60*(N:Int)
  have h : x ≤ -241 := by dsimp [x]; omega
  refine ⟨(x,60-x),?_,?_⟩
  · change x ≤ -(N:Int)
    dsimp [x]
    omega
  intro k same
  have eq : move (-1,1) k (x,60-x) = (x-k,60-(x-k)) := by
    simp only [move,shift,scale,Prod.mk.injEq]
    constructor <;> omega
  rw [eq,line law x h,line law _ (by omega)] at same
  dsimp [x] at same
  omega

end AtlasFrontier.Short1300.Diagonal
