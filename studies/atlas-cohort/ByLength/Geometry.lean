import ByLength.Lower

/-! Lower bounds on the number of physical cells charged by any sufficient
list of comparisons in the rectangular query model. -/
namespace AtlasFrontier.ByLength
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier Short1300.Mask Short2000.Triple
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- The two corners where both signed representatives of a shift could
leave the hull. The half shift uses 21, the third shifts use 14 and 28. -/
def Fits (z : Cell) (k : Int) : Prop :=
  (124-k ≤ z.1 ∨ -281+k ≤ z.2) ∧ (z.1 ≤ 172-k ∨ z.2 ≤ -243+k)

def ClearCorners (z : Cell) : Prop :=
  Fits z 21 ∧ Fits z 14 ∧ Fits z 28

private theorem diagonal_cell {r : Short16.Entry} {q : Query} (meas : q.Measured r)
    (drift : r.c.drift = (42,-42)) (box : r.box = ⟨82,-281,91,81⟩)
    (z : Cell) (inside : r.box.Inside z) (clear : ClearCorners z)
    (eq : z.1 + z.2 = q.label.1 + q.label.2)
    (dv : (21 : Int) ∣ z.1-q.label.1 ∨ (14 : Int) ∣ z.1-q.label.1) :
    1 ≤ q.cells.length := by
  have hit (w : Cell) (hw : r.box.Inside w)
      (se : w.1 + w.2 = q.label.1 + q.label.2)
      (de : (42 : Int) ∣ w.1-q.label.1) : 1 ≤ q.cells.length := by
    apply List.length_pos_of_mem (a := w)
    apply (meas.1 _).mpr
    refine ⟨hw, ?_⟩
    rw [drift]
    simp [driftKey,copyIndex]
    <;> omega
  have place (k : Int) (bounds : 0 ≤ k ∧ k ≤ 42) (fit : Fits z k) (div : (42 : Int) ∣ z.1+k-q.label.1) :
      1 ≤ q.cells.length := by
    unfold Fits at fit
    by_cases pass : z.1 ≤ 172-k ∧ -281+k ≤ z.2
    · apply hit (z.1+k,z.2-k) _ _ div
      · simp only [box,Panel.Inside] at inside ⊢; omega
      · dsimp; omega
    · apply hit (z.1+k-42,z.2-k+42)
      · simp only [box,Panel.Inside] at inside ⊢; omega
      · dsimp; omega
      · dsimp; omega
  have choice : (42 : Int) ∣ z.1-q.label.1 ∨ (42 : Int) ∣ z.1+21-q.label.1 ∨
      (42 : Int) ∣ z.1+14-q.label.1 ∨ (42 : Int) ∣ z.1+28-q.label.1 := by omega
  rcases choice with a | b | c | d
  · exact hit z inside eq a
  · exact place 21 (by decide) clear.1 b
  · exact place 14 (by decide) clear.2.1 c
  · exact place 28 (by decide) clear.2.2 d

theorem diagonal_charge {r : Short16.Entry} {t : Trial} {qs : List Query} {n h p : Nat}
    (ok : Checked r t qs n) (enough : Sample418.enough p t = true)
    (span : t.span = 42) (step : t.step = (1,-1))
    (which : h = 21 ∨ h = 14) (mass : 42 ∣ h*p)
    (drift : r.c.drift = (42,-42)) (box : r.box = ⟨82,-281,91,81⟩)
    (clear : ∀ i < r.c.lag, ClearCorners (site r i)) :
    ∃ a ∈ qs, ∃ b ∈ qs, 1 ≤ a.cells.length ∧ 1 ≤ b.cells.length ∧
      a.cells.length + b.cells.length ≤ n ∧
      ((b.label.1-a.label.1)%42 = h ∨ (b.label.1-a.label.1)%42 = 42-(h : Int)) := by
  obtain ⟨a,b,k,i,left,right,dv,eq,hi,key,cost,ha,hb,neq⟩ :=
    ok.required (h := h) enough (by omega) (by rw [span]; rcases which with rfl|rfl <;> decide)
      (by rw [span]; exact mass)
  have inside : r.box.Inside (site r i) := r.tight.cover i hi
  rw [drift] at key neq
  rw [step] at eq
  simp only [driftKey,Prod.mk.injEq] at key
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  simp only [move,TurmiteInterop.shift,scale] at hx hy
  have div : 21 ∣ k ∨ 14 ∣ k := by rcases which with rfl|rfl <;> simp [dv]
  refine ⟨a,ha,b,hb,diagonal_cell left drift box _ inside (clear i hi) (by omega) (by omega),
    diagonal_cell right drift box _ inside (clear i hi) (by omega) (by omega),cost,?_⟩
  simp [driftKey,copyIndex] at neq
  rcases which with rfl|rfl <;> omega

theorem diagonal_limit {r : Short16.Entry} {t : Trial} {qs : List Query} {n : Nat}
    (ok : Checked r t qs n) (enough : Sample418.enough r.c.lag t = true)
    (span : t.span = 42) (step : t.step = (1,-1))
    (lag : r.c.lag = 22280) (drift : r.c.drift = (42,-42)) (box : r.box = ⟨82,-281,91,81⟩)
    (clear : ∀ i < r.c.lag, ClearCorners (site r i)) :
    2 ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := diagonal_charge ok enough span step (Or.inl rfl)
    (by rw [lag]; decide) drift box clear
  omega

private theorem three {α : Type} {a b c : α} {xs : List α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ xs.length := by
  match xs with
  | [] => simp at ha
  | [_] => simp at ha hb; exact False.elim (ab (ha.trans hb.symm))
  | [_,_] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      contradiction
  | _ :: _ :: _ :: _ => simp

private theorem west_cells {r : Short16.Entry} {q : Query} (meas : q.Measured r)
    (drift : r.c.drift = (-8,0)) (box : r.box = ⟨-279,-97,26,16⟩)
    (row : -97 ≤ q.label.2 ∧ q.label.2 ≤ -82) :
    3 ≤ q.cells.length := by
  let x := -279 + (q.label.1+279)%8
  have hit (i : Int) (lo : 0 ≤ i) (hi : i ≤ 2) : (x+8*i,q.label.2) ∈ q.cells := by
    apply (meas.1 _).mpr
    rw [drift,box]
    simp [x,Panel.Inside,driftKey,copyIndex,Int.ediv_neg]
    <;> omega
  apply three (hit 0 (by decide) (by decide)) (hit 1 (by decide) (by decide))
    (hit 2 (by decide) (by decide)) <;> simp <;> omega

theorem west_limit {r : Short16.Entry} {t : Trial} {qs : List Query} {n : Nat}
    (ok : Checked r t qs n) (enough : Sample418.enough r.c.lag t = true)
    (span : t.span = 8) (step : t.step = (-1,0))
    (lag : r.c.lag = 780) (drift : r.c.drift = (-8,0)) (box : r.box = ⟨-279,-97,26,16⟩) :
    6 ≤ n := by
  obtain ⟨a,b,k,i,left,right,_,eq,hi,key,cost,_⟩ :=
    ok.required (h := 4) enough (by rw [span]; decide) (by rw [span]; decide)
      (by rw [span,lag]; decide)
  have inside : r.box.Inside (site r i) := r.tight.cover i hi
  rw [drift] at key
  rw [step] at eq
  simp only [box,Panel.Inside] at inside
  simp only [driftKey,Prod.mk.injEq] at key
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  simp only [move,TurmiteInterop.shift,scale] at hx hy
  have one := west_cells left drift box (by omega)
  have two := west_cells right drift box (by omega)
  omega

end AtlasFrontier.ByLength
