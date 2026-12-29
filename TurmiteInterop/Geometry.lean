module

public import TurmiteInterop.Model

/-! Word-walker invariants and a finite bound on the lag of visits to one site.
Adapted from TurmiteLean's Memory.Common and Memory.Bound (MIT). -/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop

variable {w : Word} {s : State}

theorem paint_blank : Painted blank := ⟨[], fun _ _ => rfl⟩

theorem valid_blank (w : Word) : Valid w blank :=
  fun _ => List.length_pos_iff.mpr w.nonempty

theorem next_dir (w : Word) (s : State) (t : Nat) :
    dir w s (t+1) = Parity.turn (letter w (old w s t)) (dir w s t) := rfl

theorem next_pos (w : Word) (s : State) (t : Nat) :
    pos w s (t+1) = neighbour (pos w s t) (dir w s (t+1)) := rfl

theorem next_ink (w : Word) (s : State) (t : Nat) (z : Cell) :
    ink w s (t+1) z = if z = pos w s t then (old w s t + 1) % w.turns.length
      else ink w s t z := rfl

theorem valid_walk (hs : Valid w s) (t : Nat) : Valid w (walk w s t) := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    intro c
    change ink w s (t+1) c < _
    rw [next_ink]
    split
    · exact Nat.mod_lt _ (List.length_pos_iff.mpr w.nonempty)
    · exact ih c

theorem read_valid (hs : Valid w s) (t : Nat) : old w s t < w.turns.length :=
  valid_walk hs t (pos w s t)

theorem painted_walk (w : Word) (hs : Painted s) (t : Nat) : Painted (walk w s t) := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    obtain ⟨cs,hcs⟩ := ih
    refine ⟨pos w s t :: cs, fun c h => ?_⟩
    simp only [List.mem_cons, not_or] at h
    change ink w s (t+1) c = _
    rw [next_ink, ite_eq_right h.1]
    exact hcs c h.2

theorem shift_injective (v : Cell) {z z' : Cell} (h : shift v z = shift v z') : z = z' := by
  simp only [shift, Prod.mk.injEq] at h
  apply Prod.ext <;> omega

theorem shift_neighbour (v z : Cell) (d : Side) :
    neighbour (shift v z) d = shift v (neighbour z d) := by
  cases d <;> apply Prod.ext <;> simp [shift,neighbour] <;> omega

def distance (v : Cell) : Nat := v.1.natAbs + v.2.natAbs

/-- An explicit upper bound for a same-site lag on a translating tail. -/
def horizon (p : Nat) (v : Cell) : Nat :=
  ((p + distance v) / (2 * distance v)) * (p - distance v)

private def orient (u x : Int) : Int := if u < 0 then -x else x
private def level (v z : Cell) : Int := orient v.1 z.1 + orient v.2 z.2

private theorem projected (v z : Cell) :
    level v (shift v z) = level v z + distance v := by
  simp only [level,shift,orient,distance]
  split <;> split <;> omega

private theorem movement (v z : Cell) (h : Side) :
    level v z - 1 ≤ level v (neighbour z h) ∧ level v (neighbour z h) ≤ level v z + 1 := by
  cases h <;> simp only [neighbour,level,orient] <;> split <;> split <;> omega

private theorem speed (w : Word) (s : State) (v : Cell) (a b : Nat) (h : a ≤ b) :
    level v (pos w s a) - (b-a : Int) ≤ level v (pos w s b) ∧
    level v (pos w s b) ≤ level v (pos w s a) + (b-a : Int) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a;omega
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]; omega
    have := ih (by omega)
    have hs := movement v (pos w s b) (dir w s (b+1))
    rw [next_pos]
    omega

variable {N p : Nat} {v : Cell}

private theorem period_height (h : Translates w s N p v) (a : Nat) (ha : N ≤ a) (q : Nat) :
    level v (pos w s (a+q*p)) = level v (pos w s a) + (↑(q * distance v) : Int) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h _ (by omega),projected,ih,Nat.succ_mul]
    omega

/-- A computable separation from the entire prefix through N+p.
All positions in that prefix are within N+p steps of each other.
Translating a block more than N+p times exceeds that diameter. -/
theorem prefix_escape (h : Translates w s N p v) (hp : 0 < p) (hv : v ≠ (0,0))
    {t u : Nat} (ht : N + (N+p+1)*p ≤ t) (hu : u ≤ N+p) :
    pos w s u ≠ pos w s t := by
  let q := (t-N)/p
  let r := (t-N)%p
  have hq : N+p+1 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hr : r < p := Nat.mod_lt _ hp
  have eq : q*p + r = t-N := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hd : 0 < distance v := by
    simp only [distance]
    apply Classical.byContradiction
    intro hn
    exact hv (Prod.ext (by omega) (by omega))
  have far : q ≤ q * distance v := Nat.le_mul_of_pos_right q hd
  have height := period_height h (N+r) (by omega) q
  rw [show N+r+q*p = t by omega] at height
  intro same
  rw [← same] at height
  by_cases before : u ≤ N+r
  · have := (speed w s v u (N+r) before).1
    omega
  · have := (speed w s v (N+r) u (by omega)).2
    omega

private theorem lag_arithmetic (q r d p : Nat) (hd : 0 < d)
    (lo : q*d ≤ r) (hi : (q+1)*d+r ≤ p) :
    q*p+r ≤ ((p+d)/(2*d))*(p-d) := by
  have hd' : d ≤ p := by rw [Nat.succ_mul] at hi; omega
  have le : q+1 ≤ (p+d)/(2*d) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.succ_mul]
    rw [Nat.succ_mul] at hi
    omega
  have bound : q*p+r ≤ (q+1)*(p-d) := by
    rw [Nat.mul_sub,Nat.succ_mul]
    omega
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ le)

/-- Bound every pair of visits on the tail, not just consecutive reads.
No assumptions on the tape or the two kinds of turns are used. -/
theorem return_lag (h : Translates w s N p v) (hp : 0 < p) (hv : v ≠ (0,0))
    {a b : Nat} (ha : N ≤ a) (hab : a ≤ b) (eq : pos w s b = pos w s a) :
    b ≤ a + horizon p v := by
  let q := (b-a)/p
  let r := (b-a)%p
  have he : q*p + r = b-a := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hr : r < p := Nat.mod_lt _ hp
  have hd : 0 < distance v := by
    simp only [distance]
    apply Classical.byContradiction
    intro hneg
    exact hv (Prod.ext (by omega) (by omega))
  have lo : q * distance v ≤ r := by
    have h1 := (speed w s v (a+q*p) b (by omega)).1
    rw [period_height h a ha q,eq] at h1
    omega
  have hi : (q+1)*distance v+r ≤ p := by
    have h2 := (speed w s v b (a+(q+1)*p) (by rw [Nat.succ_mul];omega)).2
    rw [period_height h a ha (q+1), eq, Nat.succ_mul q p] at h2
    omega
  have hl : q*p+r ≤ horizon p v := lag_arithmetic q r _ p hd lo hi
  omega

/-- Once a translating tail begins, it eventually misses every finite region. -/
theorem avoids (h : Translates w s N p v) (hp : 0 < p) (hv : v ≠ (0,0)) (cs : List Cell) :
    ∃ A, N ≤ A ∧ ∀ t, A ≤ t → pos w s t ∉ cs := by
  induction cs with
  | nil => exact ⟨N, Nat.le_refl _, fun _ _ => List.not_mem_nil⟩
  | cons c cs ih =>
    obtain ⟨a,ha,exclude⟩ := ih
    by_cases hit : ∃ b, a ≤ b ∧ pos w s b = c
    · obtain ⟨b,hb,rfl⟩ := hit
      refine ⟨b+horizon p v+1,by omega,fun t ht hc => ?_⟩
      rcases List.mem_cons.mp hc with he|he
      · have := return_lag h hp hv (a := b) (b := t) (by omega) (by omega) he
        omega
      · exact exclude t (by omega) he
    · refine ⟨a,ha,fun t ht hc => ?_⟩
      rcases List.mem_cons.mp hc with he|he
      · exact hit ⟨t,ht,he⟩
      · exact exclude t ht he

end TurmiteInterop
