module

public import Eleven.Rectangle

@[expose] public section


/-! Two ways to change the start of a full rectangular witness.
Whole-period shifts preserve the shape. A margin containing the next
copy of the departures also allows an arbitrary delay within a period. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

variable {w : Word} {v : Cell} {T p : Nat} {W : Panel}

def moved (W : Panel) (v : Cell) : Panel :=
  ⟨W.west+v.1,W.south+v.2,W.width,W.height⟩

private theorem membership {x : Cell} :
    (moved W v).Inside (shift v 1 x) ↔ W.Inside x := by
  simp [moved,Panel.Inside,shift]
  omega

private theorem preimage (z : Cell) (v : Cell) : ∃ x, z = shift v 1 x := by
  exact ⟨(z.1-v.1,z.2-v.2),by simp [shift]⟩

/-- Any certified rectangle can be moved ahead by one full period. -/
theorem advance (r : Rectangle w T p v W) : Rectangle w (T+p) p v (moved W v) := by
  have h (j) (hj : j ≤ p) : Matches (fun c => ∃ z i, W.Inside z ∧ c = shift v i z)
      v 1 (orbit w (T+p+j)) (orbit w (T+j)) := by
    simpa only [Nat.mul_one,Nat.add_assoc] using r.propagate_all 1 j hj
  refine ⟨r.positive,r.moves,?_,(h p (by omega)).cell,(h p (by omega)).heading,?_,?_,?_⟩
  · intro j hj
    rw [(h j (by omega)).cell,membership]
    exact r.inside j hj
  · intro z hz _
    obtain ⟨x,rfl⟩ := preimage z v
    exact (h p (by omega)).field _ ⟨x,1,membership.mp hz,rfl⟩
  · intro z hz out
    obtain ⟨x,rfl⟩ := preimage z v
    have hx := membership.mp hz
    have same := (h 0 (by omega)).field x ⟨x,0,hx,(shift_zero _ _).symm⟩
    exact same.trans (r.leading x hx fun inside => out (membership.mpr inside))
  · intro z hz k out
    obtain ⟨x,rfl⟩ := preimage z v
    have hx := membership.mp hz
    have comm : shift v k (shift v 1 x) = shift v 1 (shift v k x) := by
      rw [shift_comp,next_shift]
    rw [comm] at out ⊢
    have same := (h 0 (by omega)).field (shift v k x) ⟨x,k,hx,rfl⟩
    exact same.trans (r.ahead x hx k fun inside => out (membership.mpr inside))

/-- With room for the next copy of every departure, the exact same
rectangle also works at every intermediate start. -/
theorem delay (r : Rectangle w T p v W)
    (room : ∀ i, i < p → W.Inside (shift v 1 (orbit w (T+i)).cell))
    (j : Nat) (hj : j ≤ p) : Rectangle w (T+j) p v W := by
  have h : Matches (fun c => ∃ z i, W.Inside z ∧ c = shift v i z)
      v 1 (orbit w (T+j+p)) (orbit w (T+j)) := by
    rw [Nat.add_right_comm T j p]
    simpa only [Nat.mul_one,Nat.add_assoc] using r.propagate_all 1 j hj
  have unchanged (z : Cell) (skip : ∀ i, i < p → z ≠ (orbit w (T+i)).cell) :
      (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
    clear h
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_succ,orbit,step]
      simpa only [skip i hj,ite_false] using ih (by omega)
  refine ⟨r.positive,r.moves,?_,h.cell,h.heading,?_,?_,?_⟩
  · intro i hi
    by_cases first : j+i < p
    · rw [Nat.add_assoc]
      exact r.inside _ first
    let k := j+i-p
    have eq : T+j+i = T+k+p := by unfold k; omega
    have cell := (r.propagate_all 1 k (by unfold k;omega)).cell
    rw [Nat.mul_one,← Nat.add_assoc,Nat.add_right_comm T p k] at cell
    rw [eq,cell]
    exact room k (by unfold k;omega)
  · intro z hz _
    exact h.field _ ⟨z,0,hz,(shift_zero _ _).symm⟩
  · intro z hz out
    rw [unchanged z (fun i hi e => out (e.symm ▸ room i hi))]
    exact r.leading z hz out
  · intro z hz k out
    rw [unchanged (shift v k z) (fun i hi e => out (e.symm ▸ r.inside i hi))]
    exact r.ahead z hz k out

/-- One certificate with margin suffices for all later starts. Only the
location of the panel needs to vary. -/
theorem all_later (r : Rectangle w T p v W)
    (room : ∀ i, i < p → W.Inside (shift v 1 (orbit w (T+i)).cell))
    (t : Nat) (ht : T ≤ t) : ∃ V, Rectangle w t p v V ∧ V.width = W.width ∧ V.height = W.height := by
  let j := (t-T)%p
  let k := (t-T)/p
  have hj : j < p := Nat.mod_lt _ r.positive
  have eq : t = T+j+p*k := by
    have := Nat.mod_add_div (t-T) p
    unfold j k
    omega
  have many (n : Nat) : ∃ V, Rectangle w (T+j+p*n) p v V ∧
      V.width = W.width ∧ V.height = W.height := by
    induction n with
    | zero => exact ⟨W,r.delay room j (by omega),rfl,rfl⟩
    | succ n ih =>
      obtain ⟨V,h,a,b⟩ := ih
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ⟨moved V v,h.advance,a,b⟩
  rw [eq]
  exact many k

end AtlasFrontier.Rectangle
