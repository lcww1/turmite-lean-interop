import Corner.Reduction

/-! Success at a fixed start is downward closed along divisibility.
Every translating observation tail of a blank walk eventually has
full rectangles for every multiple, with one common time bound. -/
namespace AtlasFrontier.Rectangle
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
variable {w : Word} {T p m n : Nat} {d : Cell} {U W : Panel}

theorem divisor (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (hn : 0 < n) (hm : 0 < m) (div : n ∣ m)
    (r : Rectangle w T (p*m) (scale d m) W)
    (u : Hull w T (p*n) U) : Rectangle w T (p*n) (scale d n) U := by
  obtain ⟨k,rfl⟩ := div
  have h : Translation.Events w (scale d n) (p*n) T := by
    intro t ht
    exact (repeat_observe tr t ht n).trans (by simp [translate,shift,scale])
  have e : scale d (n*k) = ((k:Int)*(scale d n).1,(k:Int)*(scale d n).2) := by
    simp only [scale,Int.natCast_mul,← Int.mul_assoc,Int.mul_comm (k:Int) (n:Int)]
  rw [← Nat.mul_assoc,e] at r
  exact r.reduce_lag h (Nat.mul_pos hp hn) (TurmiteInterop.Itinerary.scale_ne hd hn)
    (Nat.pos_of_mul_pos_left hm) u

/-- A separating coordinate increases by at least one per period. -/
structure Axis (d : Cell) (f : Cell → Int) : Prop where
  start : f (0,0) = 0
  step : ∀ z h, f z - 1 ≤ f (neighbour z h) ∧ f (neighbour z h) ≤ f z + 1
  drift : ∀ z (k : Nat), f z + (k:Int) ≤ f (shift d k z)
  closed : ∀ K : Int, BoxClosed (fun z => K ≤ f z)

theorem axis_exists (hd : d ≠ (0,0)) : ∃ f, Axis d f := by
  have aux (x : Int) (h : 1 ≤ x) (k : Nat) : (k:Int) ≤ (k:Int)*x := by
    simpa using Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)
  by_cases x : d.1 = 0
  · have y : d.2 ≠ 0 := fun e => hd (Prod.ext x e)
    by_cases s : 0 < d.2
    · refine ⟨Prod.snd,rfl,?_,fun z k => Int.add_le_add_left (aux _ s k) _,?_⟩
      · intro z h; cases h <;> simp [neighbour] <;> omega
      · intro K a b c e z ha hb hc he h; unfold Between at h; omega
    · refine ⟨fun z => -z.2,rfl,?_,?_,?_⟩
      · intro z h; cases h <;> simp [neighbour] <;> omega
      · intro z k
        have h := aux (-d.2) (by omega) k
        rw [Int.mul_neg] at h
        simp only [shift]; omega
      · intro K a b c e z ha hb hc he h; unfold Between at h; omega
  by_cases s : 0 < d.1
  · refine ⟨Prod.fst,rfl,?_,fun z k => Int.add_le_add_left (aux _ s k) _,?_⟩
    · intro z h; cases h <;> simp [neighbour] <;> omega
    · intro K a b c e z ha hb hc he h; unfold Between at h; omega
  · refine ⟨fun z => -z.1,rfl,?_,?_,?_⟩
    · intro z h; cases h <;> simp [neighbour] <;> omega
    · intro z k
      have h := aux (-d.1) (by omega) k
      rw [Int.mul_neg] at h
      simp only [shift]; omega
    · intro K a b c e z ha hb hc he h; unfold Between at h; omega

theorem free_half_plane {f : Cell → Int} (a : Axis d f) (w : Word) (t : Nat) :
    (-(t:Int) ≤ f (orbit w t).cell ∧ f (orbit w t).cell ≤ t) ∧
    ∀ z, (t:Int) ≤ f z → (orbit w t).symbols z = 0 := by
  induction t with
  | zero => exact ⟨by simp [orbit,blank,a.start],fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨bounds,clear⟩ := ih
    constructor
    · have h := a.step (orbit w t).cell (step w (orbit w t)).heading
      simp only [orbit,step] at h ⊢
      omega
    · intro z hz
      have ne : z ≠ (orbit w t).cell := by intro eq; rw [eq] at hz; omega
      simp only [orbit,step,ne,ite_false,clear z (by omega)]

/-- A common upper bound, deliberately independent of the lag multiplier.
The first actual permanent success can be much earlier. -/
theorem permanent (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    {S : Nat} (lo : T+p*(2*(T+p)) ≤ S) (hm : 0 < m)
    (u : Hull w S (p*m) U) : Rectangle w S (p*m) (scale d m) U := by
  obtain ⟨f,a⟩ := axis_exists hd
  let R := fun z => ((T+p:Nat):Int) ≤ f z
  have forward (z) (hz : R z) (k : Nat) : R (shift d k z) := by
    have := a.drift z k
    unfold R at *
    omega
  have active (t : Nat) (ht : S ≤ t) : R (orbit w t).cell := by
    let k := (t-T)/p
    let i := (t-T)%p
    have hi : i < p := Nat.mod_lt _ hp
    have eq : t = T+i+p*k := by
      have := Nat.mod_add_div (t-T) p
      unfold i k
      omega
    have far : 2*(T+p) ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by
      rw [Nat.mul_comm]; omega)
    have e : (orbit w (T+i+p*k)).cell = shift d k (orbit w (T+i)).cell :=
      congrArg Reading.cell (repeat_observe tr (T+i) (by omega) k)
    unfold R
    rw [eq,e]
    have := a.drift (orbit w (T+i)).cell k
    have := (free_half_plane a w (T+i)).1.1
    omega
  have once (t : Nat) (ht : T ≤ t) (z : Cell) (hz : R z) :
      (orbit w (t+p)).symbols (shift d 1 z) = (orbit w t).symbols z := by
    apply agreement tr _ t ht
    rw [(free_half_plane a w (T+p)).2 _ (forward _ hz 1),
        (free_half_plane a w T).2 z (by unfold R at hz; omega)]
  have fields (n : Nat) (z : Cell) (hz : R z) :
      (orbit w (S+p*n)).symbols (shift d n z) = (orbit w S).symbols z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,
        once (S+p*n) (by omega) _ (forward z hz n),ih]
  have e := repeat_observe tr S (by omega) m
  refine of_region (R := R) (Nat.mul_pos hp hm) (TurmiteInterop.Itinerary.scale_ne hd hm) ?_
    ⟨?_,congrArg Reading.heading e,?_⟩
    (u.minimal R (a.closed _) (fun i _ => active (S+i) (by omega))) u.cover
  · intro z hz n
    simpa [scale,shift,Int.natCast_mul,Int.mul_assoc] using forward z hz (n*m)
  · simpa [scale,shift,translate,State.observe] using congrArg Reading.cell e
  · intro z hz
    simpa [scale,shift] using fields m z hz

/-- Eventual full observation translation is equivalent to eventual
rectangle success simultaneously for all multiples. -/
theorem permanent_iff (w : Word) (hp : 0 < p) (hd : d ≠ (0,0)) :
    (∃ T, Translation.Events w d p T) ↔
    ∃ E, ∀ S, E ≤ S → ∀ m : Nat, 0 < m →
      ∃ W, Rectangle w S (p*m) (scale d m) W := by
  constructor
  · rintro ⟨T,tr⟩
    refine ⟨T+p*(2*(T+p)),?_⟩
    intro S hs m hm
    obtain ⟨U,u⟩ := hull_exists w S (Nat.mul_pos hp hm)
    exact ⟨U,permanent tr hp hd hs hm u⟩
  · rintro ⟨E,all⟩
    obtain ⟨W,r⟩ := all E (Nat.le_refl _) 1 (by decide)
    have one : scale d 1 = d := by simp [scale]
    rw [one,Nat.mul_one] at r
    exact ⟨E,r.readings⟩

end AtlasFrontier.Rectangle
