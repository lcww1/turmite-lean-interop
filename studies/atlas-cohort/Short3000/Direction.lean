import Short1600.Ladder

/-! Use the y coordinate for downstream half-planes when the drift
is vertical. The copy index then uses this same coordinate. -/
namespace AtlasFrontier.Short3000.Direction
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections Short700.Packets
open Short1300.Mask Short1600.Spatial
set_option autoImplicit false

def far (g : Cell) (N : Nat) (z : Cell) :=
  if g.1 = 0 then beyond g.swap N z.swap else beyond g N z

structure Levels (w : Word) (g : Cell) (d a b c : Nat) : Prop where
  ordered : ∀ n, 0 < n → (Ordered w g n ↔ d ∣ n)
  counts : ∀ n, (∃ N, ∀ z, far g N z → ∀ j,
    Seen w z j ↔ Seen w (move g n z) j) ↔ a ∣ n
  colours : ∀ n, (∃ N, ∀ z, far g N z → ∀ k,
    Available w z k ↔ Available w (move g n z) k) ↔ b ∣ n
  sites : ∀ n, (∃ N, ∀ z, far g N z →
    (Fixed w z ↔ Fixed w (move g n z))) ↔ c ∣ n
  positive : 0 < c
  chain : c ∣ b ∧ b ∣ a ∧ a ∣ d

variable {w : Word} {g : Cell} {d a b c : Nat}

theorem of_x (x : g.1 ≠ 0) (h : Stages w g d a b c) : Levels w g d a b c := by
  refine ⟨h.ordered,?_,?_,?_,h.positive,h.chain⟩
  · simpa only [VisitPeriod,far,x,ite_false] using h.counts
  · simpa only [PalettePeriod,far,x,ite_false] using h.colours
  · simpa only [Period,far,x,ite_false] using h.sites

-- Adapt the argument of Short1300.Mask.eventual to a vertical copy index.
private theorem upper (f : Nat → Int) (t : Nat) :
    ∃ B : Nat, ∀ i, i < t → f i < (B:Int) := by
  induction t with
  | zero => exact ⟨0,fun _ i => by omega⟩
  | succ t ih =>
    obtain ⟨B,hb⟩ := ih
    refine ⟨B+(f t).toNat+1,fun i hi => ?_⟩
    by_cases e : i = t
    · subst i; omega
    have := hb i (by omega)
    omega

/-- Every late address, including a cell never visited by the ant. -/
theorem eventual (p : Plan w blank) (ax : p.v.1 = 0) (h : Down p.v.swap g.swap) :
    ∃ N, ∀ z, beyond g.swap N z.swap →
      (∀ j, Seen w z j ↔ j < amount p z) ∧
      (∀ a, Available w z a ↔ a ∈ choices p z) ∧
      (Fixed w z ↔ forced p z) := by
  obtain ⟨C,M,ready⟩ := exists_ready p
  obtain ⟨B,past⟩ := upper (fun u => copyIndex p.v (pos w blank u)) p.N
  obtain ⟨N,high⟩ := h.high (C+B)
  refine ⟨N,fun z hz => ?_⟩
  have nonzero : p.v.2 ≠ 0 := by
    unfold Down Prod.swap at h
    omega
  have far : ((C+B : Nat):Int) ≤ copyIndex p.v z := by
    simpa only [copyIndex,Prod.swap,ax,nonzero,ite_true,ite_false]
      using high z.swap hz
  suffices pair : (∀ j, Seen w z j ↔ j < amount p z) ∧
      (∀ a, Available w z a ↔ a ∈ choices p z) from
    ⟨pair.1,pair.2,by simp only [Short1300.Mask.fixed_iff,forced,pair.2]⟩
  by_cases mem : driftKey p.v z ∈ p.keys
  · let i := (copyIndex p.v z-C).toNat
    have recover : site p C i (driftKey p.v z) = z := rebuild (by unfold i;omega)
    constructor
    · intro j
      have a := ready.frequency mem i j
      rw [recover] at a
      exact a
    intro a
    have b := ready.phases mem i a
    rw [recover] at b
    rw [available_iff]
    exact b.symm
  have empty : amount p z = 0 := List.count_eq_zero_of_not_mem mem
  have never (u : Nat) : pos w blank u ≠ z := by
    intro hit
    by_cases pre : u < p.N
    · have a : copyIndex p.v (pos w blank u) < (B:Int) := past u pre
      rw [hit] at a
      omega
    exact mem ((p.mem_keys (Nat.le_of_not_lt pre)).mpr
      ⟨u,Nat.le_refl u,Nat.lt_add_of_pos_right p.positive,by rw [hit]⟩)
  constructor
  · intro j
    rw [empty]
    exact ⟨fun ⟨t,hit,_⟩ => (never t hit).elim,fun no => by omega⟩
  intro a
  rw [choices,empty]
  simp [available_iff,Fits,never,Short19.phases]

/-- One-step stability of the visit counts gives the three unordered
periods at once, including cells that remain unvisited. -/
theorem axial (p : Plan w blank) (disp : scale g d = p.v)
    (x : g.1 = 0) (ax : p.v.1 = 0) (h : Down p.v.swap g.swap)
    (one : Stable p g id 1) : Levels w g d 1 1 1 := by
  obtain ⟨N,ok⟩ := eventual p ax h
  have moved (n : Nat) (z : Cell) (hz : far g N z) :
      beyond g.swap N (move g n z).swap := by
    simp only [far,x,ite_true] at hz
    exact beyond_move hz n
  have eq (n : Nat) (z : Cell) : amount p z = amount p (move g n z) := by
    simpa only [id,Nat.one_mul] using one.multiple n z
  have here (z : Cell) (hz : far g N z) := ok z (by simpa only [far,x,ite_true] using hz)
  refine ⟨ordered p disp,?_,?_,?_,by decide,by simp⟩
  · intro n
    refine ⟨fun _ => Nat.one_dvd _,fun _ => ⟨N,fun z hz j => ?_⟩⟩
    rw [(here z hz).1,(ok _ (moved n z hz)).1,eq n z]
  · intro n
    refine ⟨fun _ => Nat.one_dvd _,fun _ => ⟨N,fun z hz k => ?_⟩⟩
    rw [(here z hz).2.1,(ok _ (moved n z hz)).2.1]
    simp only [choices,eq n z]
  · intro n
    refine ⟨fun _ => Nat.one_dvd _,fun _ => ⟨N,fun z hz => ?_⟩⟩
    rw [(here z hz).2.2,(ok _ (moved n z hz)).2.2]
    simp only [forced,choices,eq n z]

end AtlasFrontier.Short3000.Direction
