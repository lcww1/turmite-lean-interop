import Short1600.Spatial

/-! Four spatial periods along the same direction, starting with the
ordered trajectory. Each positive period divides the one before it. -/
namespace AtlasFrontier.Short1600.Spatial
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask
set_option autoImplicit false

/-- An eventual translation of the ordered blank path, by some positive lag. -/
def Ordered (w : Word) (g : Cell) (n : Nat) : Prop :=
  ∃ q N, 0 < q ∧ Translates w blank N q (scale g n)

variable {w : Word} {g : Cell} {d a b c : Nat}

private theorem iterated (g : Cell) (d k : Nat) :
    scale (scale g d) k = scale g (d*k) := by
  simp only [scale,Prod.mk.injEq,Int.natCast_mul]
  rw [Int.mul_comm (d:Int) (k:Int),Int.mul_assoc,Int.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem ordered (p : Plan w blank) (disp : scale g d = p.v) (n : Nat) (pos : 0 < n) :
    Ordered w g n ↔ d ∣ n := by
  constructor
  · rintro ⟨q,N,hq,tr⟩
    obtain ⟨k,_,_,e⟩ := p.multiples hq tr
    have nonzero : g ≠ (0,0) := by
      rintro rfl
      exact p.moves (by rw [← disp]; simp [scale])
    rw [← disp,iterated] at e
    exact ⟨k,scale_inj nonzero e⟩
  rintro ⟨k,rfl⟩
  have positive : 0 < k := Nat.pos_of_mul_pos_left pos
  refine ⟨p.p*k,p.N,Nat.mul_pos p.positive positive,?_⟩
  rw [← iterated,disp]
  exact iterate p.tr k

structure Stages (w : Word) (g : Cell) (d a b c : Nat) : Prop extends Periods w g a b c where
  ordered : ∀ n, 0 < n → (Ordered w g n ↔ d ∣ n)
  positive : 0 < c
  chain : c ∣ b ∧ b ∣ a ∧ a ∣ d

theorem stages_of_periods (p : Plan w blank) (disp : scale g d = p.v)
    (down : Down p.v g) (laws : Periods w g a b c) : Stages w g d a b c := by
  have top : a ∣ d := (laws.counts d).mp (whole p down disp (Nat.dvd_refl d))
  have mid : b ∣ a :=
    (laws.colours a).mp (visits_palette p down a ((laws.counts a).mpr (Nat.dvd_refl a)))
  have low : c ∣ b :=
    (laws.sites b).mp ((laws.colours b).mpr (Nat.dvd_refl b)).forced
  have dpos : 0 < d := by
    cases d with
    | zero => exact (p.moves (by rw [← disp];simp [scale])).elim
    | succ => exact Nat.succ_pos _
  exact ⟨laws,ordered p disp,Nat.pos_of_dvd_of_pos (Nat.dvd_trans low (Nat.dvd_trans mid top)) dpos,
    low,mid,top⟩

private theorem ratio {m n : Nat} (div : m ∣ n) (lt : m < n) :
    ∃ k, 1 < k ∧ n = m*k := by
  obtain ⟨k,rfl⟩ := div
  refine ⟨k,?_,rfl⟩
  cases k with
  | zero => simp at lt
  | succ k =>
    cases k with
    | zero => simp at lt
    | succ => omega

/-- A triple strict reduction needs at least three nonunit factors in the
ordered period and at least two left after passing to multiplicities. -/
theorem Stages.triple (h : Stages w g d a b c) (s : a < d) (t : b < a) (u : c < b) :
    ∃ i j k, 1 < i ∧ 1 < j ∧ 1 < k ∧ b = c*i ∧ a = c*i*j ∧ d = c*i*j*k := by
  obtain ⟨i,hi,eq1⟩ := ratio h.chain.1 u
  obtain ⟨j,hj,eq2⟩ := ratio h.chain.2.1 t
  obtain ⟨k,hk,eq3⟩ := ratio h.chain.2.2 s
  exact ⟨i,j,k,hi,hj,hk,eq1,by rw [eq2,eq1],by rw [eq3,eq2,eq1]⟩

end AtlasFrontier.Short1600.Spatial
