module

public import Twelve.Comparison
public import Twelve.Delay

@[expose] public section


/-! Keep the southwest corner fixed when extending a (1,1) rectangle.
Blank space northeast of the initial box can be certified by one snapshot. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

def grow (W : Panel) (n : Nat) : Panel :=
  ⟨W.west,W.south,W.width+n,W.height+n⟩

/-- The whole northeast quadrant, apart from the original box, is blank. -/
def ClearNE (w : Word) (T : Nat) (W : Panel) : Prop :=
  ∀ z : Cell, W.west ≤ z.1 → W.south ≤ z.2 → ¬ W.Inside z → (orbit w T).symbols z = 0

theorem clearNE_of_snapshot {r : Window} {bits : Nat} {b : Zone} {T : Nat} {W : Panel}
    {s : TurmiteInterop.Replay.Snapshot}
    (seg : (r.frame bits).Segment (ant b) TurmiteInterop.Replay.initial s T)
    (ok : (r.box.cells.all fun z => decide (W.west ≤ z.1 → W.south ≤ z.2 →
      ¬ W.Inside z → (r.frame bits).read s.board z = 0)) = true) :
    ClearNE b.word T W := by
  intro z hx hy off
  rw [(Comparison.state_at seg).2.2]
  by_cases mem : r.box.Inside z
  · exact (of_decide_eq_true (List.all_eq_true.mp ok z (r.box.covers mem))) hx hy off
  · exact ite_eq_right mem

variable {w : Word} {T p : Nat} {W : Panel}

private theorem included {n : Nat} {z : Cell} (h : W.Inside z) :
    (grow W n).Inside z := by
  simp [grow,Panel.Inside] at h ⊢
  omega

/-- No new writes occur in the added rows and columns during the first period. -/
theorem enlarge (r : Rectangle w T p (1,1) W) (clear : ClearNE w T W) (n : Nat) :
    Rectangle w T p (1,1) (grow W n) := by
  have unchanged (z : Cell) (off : ¬ W.Inside z) (j : Nat) (hj : j ≤ p) :
      (orbit w (T+j)).symbols z = (orbit w T).symbols z := by
    induction j with
    | zero => rfl
    | succ i ih =>
      have ne : z ≠ (orbit w (T+i)).cell := fun h => off (h.symm ▸ r.inside i hj)
      rw [Nat.add_succ,orbit,step]
      simpa only [ne,ite_false] using ih (by omega)
  have bound (z : Cell) (hz : (grow W n).Inside z) (k : Nat)
      (off : ¬ W.Inside (shift (1,1) k z)) :
      (orbit w T).symbols (shift (1,1) k z) = 0 := by
    apply clear _ _ _ off <;> simp [shift,grow,Panel.Inside] at hz ⊢ <;> omega
  have blank (z : Cell) (hz : (grow W n).Inside z)
      (off : ¬ W.Inside (shift (1,1) 1 z)) : (orbit w T).symbols z = 0 := by
    by_cases inside : W.Inside z
    · exact r.leading _ inside off
    exact clear z hz.1 hz.2.2.1 inside
  refine ⟨r.positive,r.moves,fun i hi => included (r.inside i hi),r.cell,r.heading,?_,?_,?_⟩
  · intro z hz _
    by_cases inside : W.Inside (shift (1,1) 1 z)
    · apply r.overlap _ _ inside
      simp [grow,shift,Panel.Inside] at hz inside ⊢
      omega
    rw [unchanged _ inside p (by omega),bound z hz 1 inside,blank z hz inside]
  · exact fun z hz off => blank z hz (fun mem => off (included mem))
  · exact fun z hz k off => bound z hz k (fun mem => off (included mem))

/-- A single fixed panel certifies all starts from T to T + p*n.
For each whole period of freedom, add one row and one column. -/
theorem through (r : Rectangle w T p (1,1) W) (clear : ClearNE w T W) (n : Nat)
    (t : Nat) (lo : T ≤ t) (hi : t ≤ T+p*n) :
    Rectangle w t p (1,1) (grow W n) := by
  have room (k : Nat) (lt : k < n) (j : Nat) (hj : j < p) :
      (grow W n).Inside (shift (1,1) 1 (orbit w (T+p*k+j)).cell) := by
    rw [Nat.add_assoc,(r.propagate_all k j (by omega)).cell,next_shift]
    have inside := r.inside j hj
    simp [grow,shift,Panel.Inside] at inside ⊢
    omega
  have many (i : Nat) (le : i ≤ n) :
      Rectangle w (T+p*i) p (1,1) (grow W n) := by
    induction i with
    | zero => simpa using r.enlarge clear n
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (ih (by omega)).delay (room i le) p (by omega)
  by_cases final : t = T+p*n
  · subst t
    exact many n (by omega)
  let k := (t-T)/p
  let j := (t-T)%p
  have lt : k < n := (Nat.div_lt_iff_lt_mul r.positive).mpr (by rw [Nat.mul_comm]; omega)
  have decomp : t = T+p*k+j := by
    have := Nat.mod_add_div (t-T) p
    unfold k j
    omega
  rw [decomp]
  exact (many k (by omega)).delay (room k lt) j (Nat.le_of_lt (Nat.mod_lt _ r.positive))

end AtlasFrontier.Rectangle
