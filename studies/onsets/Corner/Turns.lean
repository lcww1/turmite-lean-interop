module

public import Corner.Onset

@[expose] public section


/-! Relative turns determine the subsequent poses up to a rigid motion.
On a translating tail of nonzero velocity that motion cannot rotate. -/
namespace AtlasFrontier
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
set_option autoImplicit false

namespace TurnGeometry

private def face : Side → Side → Side
  | .north => id
  | .east => Parity.turnRight
  | .south => Side.opposite
  | .west => Parity.turnLeft

private def rigid (a b : Cell) (r : Side) (c : Cell) : Cell :=
  match r with
  | .north => (b.1+(c.1-a.1), b.2+(c.2-a.2))
  | .east  => (b.1+(c.2-a.2), b.2-(c.1-a.1))
  | .south => (b.1-(c.1-a.1), b.2-(c.2-a.2))
  | .west  => (b.1-(c.2-a.2), b.2+(c.1-a.1))

private theorem exists_face (x y : Side) : ∃ r, face r x = y := by
  cases x <;> cases y <;>
    first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩

private theorem commute (r h : Side) (u : Rotor) :
    face r (Parity.turn u h) = Parity.turn u (face r h) := by
  cases r <;> cases h <;> cases u <;> rfl

private theorem walk (a b c : Cell) (r h : Side) :
    rigid a b r (neighbour c h) = neighbour (rigid a b r c) (face r h) := by
  cases r <;> cases h <;>
    simp [neighbour,rigid,face,Side.opposite,Parity.turnLeft,Parity.turnRight] <;> omega

private theorem no_rotation {a b c d : Cell} {r : Side} (nz : d ≠ (0,0))
    (eq : rigid a b r (shift d 1 c) = shift d 1 (rigid a b r c)) : r = .north := by
  cases r
  · rfl
  all_goals
    simp [rigid,shift] at eq
    exact False.elim (nz (Prod.ext (by simp; omega) (by simp; omega)))

variable {w : Word} {T q : Nat}

private theorem motion (turns : ∀ i, T ≤ i → relativeTurn w (i+q) = relativeTurn w i)
    {r : Side} (rot : (orbit w (T+q)).heading = face r (orbit w T).heading)
    (t : Nat) (ht : T ≤ t) :
    (orbit w (t+q)).cell = rigid (orbit w T).cell (orbit w (T+q)).cell r (orbit w t).cell ∧
    (orbit w (t+q)).heading = face r (orbit w t).heading := by
  induction ht with
  | refl =>
    refine ⟨?_,rot⟩
    cases r <;> simp [rigid]
  | @step i hi ih =>
    rw [show i+1+q = i+q+1 by omega]
    have next (n : Nat) : (orbit w (n+1)).heading =
        Parity.turn (relativeTurn w n) (orbit w n).heading := rfl
    have cell (n : Nat) : (orbit w (n+1)).cell =
        neighbour (orbit w n).cell (orbit w (n+1)).heading := rfl
    have f : (orbit w (i+q+1)).heading = face r (orbit w (i+1)).heading := by
      rw [next,next,turns i hi,ih.2,commute]
    exact ⟨by rw [cell,cell i,f,ih.1,walk],f⟩

/-- A turn period gives a pose translation with the very same lag and
start, provided some eventual positional translation has nonzero drift.
The reference translation may start later than the turn agreement. -/
theorem turns_iff_pose {B p : Nat} {d : Cell} (nz : d ≠ (0,0))
    (tail : ∀ t, B ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell) :
    (∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔
      ∃ v, ∀ t, T ≤ t → (orbit w (t+q)).cell = shift v 1 (orbit w t).cell ∧
        (orbit w (t+q)).heading = (orbit w t).heading := by
  constructor
  · intro turns
    obtain ⟨r,hr⟩ := exists_face (orbit w T).heading (orbit w (T+q)).heading
    have h := motion turns hr.symm
    have e := (h (B+T+p) (by omega)).1
    rw [show B+T+p+q=B+T+q+p by omega,tail _ (by omega),tail (B+T) (by omega),
      (h (B+T) (by omega)).1] at e
    have := no_rotation nz e.symm
    subst r
    refine ⟨((orbit w (T+q)).cell.1 - (orbit w T).cell.1,
      (orbit w (T+q)).cell.2 - (orbit w T).cell.2),?_⟩
    intro t ht
    refine ⟨?_,(h t ht).2⟩
    rw [(h t ht).1]
    simp [rigid,shift]
    omega
  · rintro ⟨v,pose⟩ t ht
    have next (n : Nat) : (orbit w (n+1)).heading =
        Parity.turn (relativeTurn w n) (orbit w n).heading := rfl
    have eq := (pose (t+1) (by omega)).2
    rw [show t+1+q=t+q+1 by omega,next,next t,(pose t ht).2] at eq
    generalize (orbit w t).heading = h at eq
    cases h <;> cases a : relativeTurn w (t+q) <;> cases b : relativeTurn w t <;>
      first | rfl | rw [a,b] at eq; contradiction

/-- A unit east component forces all positional lags to be multiples
of the reference lag, even if the two starts differ. -/
theorem divides {B p : Nat} {d v : Cell} (one : d.1 = 1)
    (tail : ∀ t, B ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell)
    (path : ∀ t, T ≤ t → (orbit w (t+q)).cell = shift v 1 (orbit w t).cell) : p ∣ q := by
  have x := iterated_drift (f := fun t => (orbit w t).cell) path (T+B) (by omega) p
  have y := iterated_drift (f := fun t => (orbit w t).cell) tail (T+B) (by omega) q
  rw [Nat.mul_comm q] at x
  have eq := congrArg Prod.fst (x.symm.trans y)
  simp [shift,one] at eq
  refine ⟨v.1.toNat,?_⟩
  by_cases hp : p = 0
  · subst p
    simp at eq
    omega
  have nonneg : 0 ≤ v.1 := by
    by_cases h : v.1 < 0
    · have lt := Int.mul_neg_of_pos_of_neg (show (0:Int) < p by omega) h
      omega
    omega
  rw [← Int.ofNat_inj,Int.natCast_mul,Int.toNat_of_nonneg nonneg]
  omega

/-- Characterize all starts and all positive turn periods at once. -/
theorem turn_periods {B p S : Nat} {d : Cell} (one : d.1 = 1)
    (tail : ∀ t, B ≤ t → (orbit w (t+p)).cell = shift d 1 (orbit w t).cell)
    (first : ∀ t, (∀ i, t ≤ i → relativeTurn w (i+p) = relativeTurn w i) ↔ S ≤ t)
    (pos : 0 < q) :
    (∀ t, T ≤ t → relativeTurn w (t+q) = relativeTurn w t) ↔ S ≤ T ∧ p ∣ q := by
  constructor
  · intro h
    have nz : d ≠ (0,0) := by rintro rfl; contradiction
    obtain ⟨v,hv⟩ := (turns_iff_pose nz tail).mp h
    exact ⟨onset_bound (relativeTurn w) id id (fun _ _ e => e) (fun _ => rfl) pos first h,
      divides one tail (v := v) (fun t ht => (hv t ht).1)⟩
  · rintro ⟨lo,k,rfl⟩ t ht
    clear pos
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,(first T).mpr lo _ (by omega),ih]

end TurnGeometry
end AtlasFrontier
