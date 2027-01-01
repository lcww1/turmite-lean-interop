import Short2000.Triple

/-! Along each cell's full-drift translates, the quotient gives the
actual late visit counts, sets of allowed phases and forced sites.
These comparisons do not privilege the horizontal axis. -/
namespace AtlasFrontier.Short2000.Triple
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short1600.Spatial Short508.Sections
set_option autoImplicit false

structure Quotient {w : Word} (p : Plan w blank) (g : Cell) (a b c : Nat) : Prop where
  counts : ∀ n, Stable p g id n ↔ a ∣ n
  phases : ∀ n, Stable p g (colours w) n ↔ b ∣ n
  sites : ∀ n, Stable p g (fixed w) n ↔ c ∣ n

variable {w : Word} {p : Plan w blank} {g : Cell} {a b c d : Nat}

private theorem maps_fixed {m n : Nat} (same : colours w m = colours w n) :
    fixed w m = fixed w n := by
  have eq (i : Nat) : i ∈ palette w m ↔ i ∈ palette w n := by
    simpa only [colours,allows,List.contains_iff_mem] using Bool.eq_iff_iff.mp (congrFun same i)
  apply Bool.eq_iff_iff.mpr
  simp only [fixed,List.all_eq_true,eq]

private theorem count_full (disp : scale g d = p.v) : Stable p g id d := by
  intro z
  rw [move,disp]
  have key := driftKey_shift p.moves z 1
  simp only [scale,Int.natCast_one,Int.one_mul] at key
  unfold amount
  rw [key]

/-- Every feature of the multiplicity has a least positive period.
Every other period is a multiple, by reducing modulo the least one. -/
theorem spectrum {α : Type} (f : Nat → α) (pos : 0 < d) (full : Stable p g f d) :
    ∃ j, 0 < j ∧ ∀ n, Stable p g f n ↔ j ∣ n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases smaller : ∃ k, 0 < k ∧ k < d ∧ Stable p g f k
    · obtain ⟨k,kpos,lt,law⟩ := smaller
      exact ih k lt kpos law
    refine ⟨d,pos,fun n => ?_⟩
    constructor
    · intro other
      apply Nat.dvd_of_mod_eq_zero
      apply Classical.byContradiction
      intro nonzero
      exact smaller ⟨n%d,by omega,Nat.mod_lt n pos,full.reduce other⟩
    rintro ⟨k,rfl⟩
    exact full.multiple k

theorem spectra (disp : scale g d = p.v) :
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ Quotient p g a b c := by
  have positive : 0 < d := by
    cases d with
    | zero => exact (p.moves (by rw [← disp];simp [scale])).elim
    | succ => exact Nat.succ_pos _
  have all := count_full disp
  obtain ⟨a,pa,A⟩ := spectrum id positive all
  obtain ⟨b,pb,B⟩ := spectrum (p:=p) (g:=g) (colours w) positive
    (all.map (fun _ _ e => congrArg (colours w) e))
  obtain ⟨c,pc,C⟩ := spectrum (p:=p) (g:=g) (fixed w) positive
    (all.map (fun _ _ e => congrArg (fixed w) e))
  exact ⟨a,b,c,pa,pb,pc,A,B,C⟩

theorem Quotient.chain (h : Quotient p g a b c) (disp : scale g d = p.v) :
    c ∣ b ∧ b ∣ a ∧ a ∣ d := by
  refine ⟨(h.sites b).mp ?_,(h.phases a).mp ?_,(h.counts d).mp ?_⟩
  · exact ((h.phases b).mpr (Nat.dvd_refl _)).map (fun _ _ => maps_fixed)
  · exact ((h.counts a).mpr (Nat.dvd_refl _)).map (fun _ _ e => congrArg (colours w) e)
  exact count_full disp

theorem late_phases (p : Plan w blank) (z : Cell) :
    ∃ K : Nat, ∀ k ≥ K, ∀ i, Available w (shift (scale p.v k) z) i ↔ i ∈ choices p z := by
  obtain ⟨C,M,ready⟩ := exists_ready p
  by_cases mem : driftKey p.v z ∈ p.keys
  · refine ⟨C+(-copyIndex p.v z).toNat,fun k hk i => ?_⟩
    let j := (copyIndex p.v z+k-C).toNat
    have recover : site p C j (driftKey p.v z) = shift (scale p.v k) z := by
      have eq : copyIndex p.v (shift (scale p.v k) z) = ↑(C+j) := by
        rw [copyIndex_shift p.moves]
        unfold j
        omega
      simpa only [driftKey_shift p.moves] using (rebuild (h:=p) eq)
    rw [← recover,available_iff]
    exact (ready.phases mem j i).symm
  have empty : amount p z = 0 := List.count_eq_zero_of_not_mem mem
  obtain ⟨K,no⟩ := late p z
  refine ⟨K,fun k hk i => ?_⟩
  have never (t : Nat) : pos w blank t ≠ shift (scale p.v k) z := by
    intro eq
    have lt := (no k hk _).mp ⟨t,eq,rfl⟩
    omega
  rw [choices,empty]
  simp [available_iff,Fits,never,Short19.phases]

theorem late_features (p : Plan w blank) (z : Cell) :
    ∃ K : Nat, ∀ k ≥ K,
      (∀ i, Available w (shift (scale p.v k) z) i ↔ colours w (amount p z) i = true) ∧
      (Fixed w (shift (scale p.v k) z) ↔ fixed w (amount p z) = true) := by
  obtain ⟨K,law⟩ := late_phases p z
  refine ⟨K,fun k hk => ⟨?_,?_⟩⟩
  · simp only [law k hk,choices,colours,allows,Short1600.Spatial.palette,List.contains_iff_mem,implies_true]
  simp only [Short1300.Mask.fixed_iff,law k hk,choices,fixed,Short1600.Spatial.palette,List.all_eq_true,beq_iff_eq]

def AlongPhases (p : Plan w blank) (g : Cell) (n : Nat) : Prop :=
  ∀ z, ∃ K : Nat, ∀ k ≥ K, ∀ i,
    Available w (shift (scale p.v k) z) i ↔ Available w (shift (scale p.v k) (move g n z)) i

def AlongFixed (p : Plan w blank) (g : Cell) (n : Nat) : Prop :=
  ∀ z, ∃ K : Nat, ∀ k ≥ K,
    Fixed w (shift (scale p.v k) z) ↔ Fixed w (shift (scale p.v k) (move g n z))

theorem phases_iff (p : Plan w blank) (g : Cell) (n : Nat) :
    AlongPhases p g n ↔ Stable p g (colours w) n := by
  constructor
  · intro law z
    funext i
    obtain ⟨K,test⟩ := law z
    obtain ⟨L,left⟩ := late_features p z
    obtain ⟨R,right⟩ := late_features p (move g n z)
    let k := K+L+R
    exact Bool.eq_iff_iff.mpr (((left k (by unfold k;omega)).1 i).symm.trans
      ((test k (by unfold k;omega) i).trans ((right k (by unfold k;omega)).1 i)))
  intro law z
  obtain ⟨L,left⟩ := late_features p z
  obtain ⟨R,right⟩ := late_features p (move g n z)
  refine ⟨L+R,fun k hk i => ?_⟩
  rw [(left k (by omega)).1,(right k (by omega)).1,law z]

theorem forced_iff (p : Plan w blank) (g : Cell) (n : Nat) :
    AlongFixed p g n ↔ Stable p g (fixed w) n := by
  constructor
  · intro law z
    obtain ⟨K,test⟩ := law z
    obtain ⟨L,left⟩ := late_features p z
    obtain ⟨R,right⟩ := late_features p (move g n z)
    let k := K+L+R
    exact Bool.eq_iff_iff.mpr ((left k (by unfold k;omega)).2.symm.trans
      ((test k (by unfold k;omega)).trans (right k (by unfold k;omega)).2))
  intro law z
  obtain ⟨L,left⟩ := late_features p z
  obtain ⟨R,right⟩ := late_features p (move g n z)
  refine ⟨L+R,fun k hk => ?_⟩
  rw [(left k (by omega)).2,(right k (by omega)).2,law z]

/-- Three exact spectra on the physical blank walk. -/
structure Levels (p : Plan w blank) (g : Cell) (a b c : Nat) : Prop where
  counts : ∀ n, Along p g n ↔ a ∣ n
  phases : ∀ n, AlongPhases p g n ↔ b ∣ n
  sites : ∀ n, AlongFixed p g n ↔ c ∣ n

theorem levels_iff : Levels p g a b c ↔ Quotient p g a b c := by
  constructor
  · intro H
    exact ⟨fun n => (along_iff p g n).symm.trans (H.counts n),
      fun n => (phases_iff p g n).symm.trans (H.phases n),
      fun n => (forced_iff p g n).symm.trans (H.sites n)⟩
  intro H
  exact ⟨fun n => (along_iff p g n).trans (H.counts n),
    fun n => (phases_iff p g n).trans (H.phases n),
    fun n => (forced_iff p g n).trans (H.sites n)⟩

/-- Where the earlier half-plane definition applies the two formulations agree. -/
theorem levels_halfplane (down : Down p.v g) :
    Levels p g a b c ↔ Periods w g a b c := by
  rw [levels_iff]
  constructor
  · intro H
    exact least_of_counts down H.counts H.phases H.sites
  intro H
  exact ⟨fun n => (visits_iff p down n).symm.trans (H.counts n),
    fun n => (colours_iff down n).symm.trans (H.colours n),
    fun n => (Short1600.Spatial.fixed_iff down n).symm.trans (H.sites n)⟩

end AtlasFrontier.Short2000.Triple
