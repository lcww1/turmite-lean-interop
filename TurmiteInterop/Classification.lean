module

public import TurmiteInterop.PhaseChoices

/-!
# Observational highways on one fixed trajectory

For cyclic L/R rules the least positional lag either works at a common
cut for every compatible tape, or all its positive multiples and absence
of any observational highway are attainable on that *same* trajectory.
See docs/Classification.md for scope and NOTICE.md for the earlier work
of Atharva Jillhewar, Hao Ke and Tim McNamara.
-/
@[expose] public section
set_option autoImplicit false
namespace TurmiteInterop.Itinerary

private theorem nonperiodic (d : Nat) (hd : 0 < d) :
    ¬ Eventual (fun q => ∃ n, q = n*n) d := by
  rintro ⟨A,period⟩
  let n := A+d
  have late : A ≤ n*n := Nat.le_trans (by unfold n; omega) (Nat.le_mul_self n)
  obtain ⟨m,hm⟩ := (period (n*n) late).mp ⟨n,rfl⟩
  by_cases h : m ≤ n
  · have := Nat.mul_le_mul h h
    omega
  · have next : n+1 ≤ m := by omega
    have bound := Nat.mul_le_mul next next
    rw [Nat.succ_mul,Nat.mul_succ] at bound
    have : d ≤ n := by unfold n; omega
    omega

namespace Plan
variable {w : Word} {s r : State} (h : Plan w s) {K n : Nat}

theorem encode_bits (c : h.Clear K) (flex : h.Flexible K) (S : Nat → Prop) :
    ∃ r, Valid w r ∧ Follows w s r ∧ ∀ d, h.InitialPeriod r d ↔ Eventual S d := by
  classical
  obtain ⟨t,ht,_,a,b,fa,fb,ne⟩ := flex
  let f := fun i => if S i then a else b
  have fit : ∀ i, Fits w s (pos w s t) (f i) := by
    intro i
    unfold f
    split <;> assumption
  obtain ⟨r,ok,path,_,periods⟩ := h.realize c ht f fit
  refine ⟨r,ok,path,fun d => ?_⟩
  have eq : ∀ i, f (i+d) = f i ↔ (S i ↔ S (i+d)) := by
    intro i
    by_cases x : S i <;> by_cases y : S (i+d) <;> simp [x,y,f,ne,Ne.symm ne]
  rw [periods,Eventual]
  simp only [eq]

theorem all_multiples (len : w.turns.length = n+1) (c : h.Clear K) (flex : h.Flexible K)
    (m : Nat) (hm : 0 < m) :
    ∃ r, Valid w r ∧ Follows w s r ∧
      LeastLag (ObsPeriod (machine w n) (encode r n)) (h.p*m) := by
  obtain ⟨r,ok,path,encodeM⟩ := h.encode_bits c flex (m ∣ ·)
  refine ⟨r,ok,path,(h.lag_iff len ok path).mpr ⟨m,hm,rfl,(encodeM m).mpr ⟨0,?_⟩⟩,?_⟩
  · intro i _
    rw [Nat.add_comm]
    exact Nat.dvd_add_iff_right (Nat.dvd_refl m)
  · intro q obs
    obtain ⟨d,hd,rfl,bits⟩ := (h.lag_iff len ok path).mp obs
    obtain ⟨Q,period⟩ := (encodeM d).mp bits
    have dv := Nat.dvd_mul_right m Q
    have eq := (period (m*Q) (Nat.le_mul_of_pos_left Q hm)).mp dv
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hd ((Nat.dvd_add_iff_right dv).mpr eq))

theorem aperiodic (len : w.turns.length = n+1) (c : h.Clear K) (flex : h.Flexible K) :
    ∃ r, Valid w r ∧ Follows w s r ∧
      ¬ Steady.Highway (machine w n) (encode r n) := by
  obtain ⟨r,ok,path,bits⟩ := h.encode_bits c flex (fun q => ∃ i, q = i*i)
  refine ⟨r,ok,path,?_⟩
  rintro ⟨T,q,u,hq,hu,obs⟩
  obtain ⟨d,hd,_,rep⟩ := (h.lag_iff len ok path (q := q)).mp ⟨hq,u,hu,T,obs⟩
  exact nonperiodic d hd ((bits d).mp rep)

theorem least_rigid (len : w.turns.length = n+1) (c : h.Clear K) (no : ¬ h.Flexible K)
    (ok : Valid w r) (path : Follows w s r) :
    LeastLag (ObsPeriod (machine w n) (encode r n)) h.p := by
  refine ⟨?_,?_⟩
  · have e := (h.repeat_iff (v := h.v) ok path h.positive).mp ⟨K,h.uniform c no ok path⟩
    obtain ⟨d,hd,eq,_,period⟩ := e
    exact (h.lag_iff len ok path).mpr ⟨d,hd,eq,period⟩
  · intro q o
    obtain ⟨d,hd,rfl,_⟩ := (h.lag_iff len ok path).mp o
    exact Nat.le_mul_of_pos_right _ hd

/-- If the reference is finitely painted, one change suffices to push
the first valid cut for p beyond any given bound. -/
theorem single_edit (c : h.Clear K) (flex : h.Flexible K) (finite : Painted s) (B : Nat) :
    ∃ r z, Valid w r ∧ Painted r ∧ Follows w s r ∧
      r.symbols z ≠ s.symbols z ∧ (∀ y, y ≠ z → r.symbols y = s.symbols y) ∧
      ¬ Repeats w r B h.p h.v ∧ ∃ A, Repeats w r A h.p h.v := by
  obtain ⟨u,hu,_,a,b,fa,fb,ne⟩ := flex
  obtain ⟨A,_,rep⟩ := same_period finite h.tr h.positive h.moves
  let i := A+B
  let t := u+h.p*i
  let z := pos w s t
  have ht : K ≤ t ∧ A ≤ t ∧ B ≤ t := by
    have l := Nat.le_mul_of_pos_left i h.positive
    unfold t i at *
    omega
  obtain ⟨x,fx,diff⟩ : ∃ x, Fits w s z x ∧ x ≠ s.symbols z := by
    have eq : Fits w s z = Fits w s (pos w s u) := h.ray_choices c hu i
    rw [eq]
    by_cases ha : a = s.symbols z
    · exact ⟨b,fb,fun e => ne (ha.trans e.symm)⟩
    · exact ⟨a,fa,ha⟩
  let r : State := {s with symbols := fun y => if y = z then x else s.symbols y}
  have atZ : r.symbols z = x := ite_eq_left rfl
  have rest : ∀ y, y ≠ z → r.symbols y = s.symbols y := fun _ e => ite_eq_right e
  have fit : ∀ y, Fits w s y (r.symbols y) := by
    intro y
    by_cases e : y = z
    · rw [e,atZ]; exact fx
    · rw [rest y e]; exact reference h.valid _
  have ok : Valid w r := fun y => (fit y).1
  have path := (follows_iff (s := s) ok rfl rfl).mpr fit
  have painted : Painted r := by
    obtain ⟨xs,hxs⟩ := finite
    refine ⟨z::xs,fun y hy => ?_⟩
    simp only [List.mem_cons,not_or] at hy
    exact (rest y hy.1).trans (hxs y hy.2)
  refine ⟨r,z,ok,painted,path,by rw [atZ]; exact diff,rest,?_,?_⟩
  · intro bad
    have shifted : pos w s (t+h.p) ≠ z := by
      have low := c.1
      rw [h.tr t (by omega)]
      intro eq
      apply h.moves
      change shift h.v z = z at eq
      have ex := congrArg Prod.fst eq; have ey := congrArg Prod.snd eq
      simp only [shift] at ex ey
      apply Prod.ext <;> omega
    have test := h.read_blocks c ok path ht.1 1
    have base := h.read_blocks c h.valid ⟨rfl,rfl⟩ ht.1 1
    rw [Nat.mul_one] at test base
    have eq := test.mp (bad t ht.2.2).2.2
    rw [rest _ shifted, base.mp (rep t ht.2.1).2.2] at eq
    exact diff (atZ.symm.trans eq.symm)
  · apply (period_iff painted h.positive h.moves).mp
    refine ⟨h.N,?_⟩
    unfold Translates; rw [path.2]; exact h.tr

/-- Complete alternative for all valid recolourings of the same trajectory.
The test only inspects sites in one cleared block. -/
theorem dichotomy (len : w.turns.length = n+1) (c : h.Clear K) :
    (¬ h.Flexible K ∧ ∀ r, Valid w r → Follows w s r →
      Repeats w r K h.p h.v ∧ LeastLag (ObsPeriod (machine w n) (encode r n)) h.p) ∨
    (h.Flexible K ∧
      (∀ m, 0 < m → ∃ r, Valid w r ∧ Follows w s r ∧
        LeastLag (ObsPeriod (machine w n) (encode r n)) (h.p*m)) ∧
      ∃ r, Valid w r ∧ Follows w s r ∧ ¬ Steady.Highway (machine w n) (encode r n)) := by
  by_cases f : h.Flexible K
  · exact .inr ⟨f,h.all_multiples len c f,h.aperiodic len c f⟩
  · exact .inl ⟨f,fun _ ok path => ⟨h.uniform c f ok path,h.least_rigid len c f ok path⟩⟩

/-- The choice of a cleared block cannot affect the outcome. -/
theorem flexible_iff (len : w.turns.length = n+1) (c : h.Clear K) :
    h.Flexible K ↔ ∃ r, Valid w r ∧ Follows w s r ∧
      ¬ Steady.Highway (machine w n) (encode r n) := by
  refine ⟨h.aperiodic len c, ?_⟩
  rintro ⟨r,ok,path,no⟩
  apply Classical.byContradiction
  intro rigid
  obtain ⟨hp,u,nu,T,obs⟩ := (h.least_rigid len c rigid ok path).1
  exact no ⟨T,h.p,u,hp,nu,obs⟩

end Plan

/-- Entry point when the caller only has a positional highway.
The original start fixes the pose and trajectory. The quantifiers over
other tapes allow arbitrary support and use the same literal alphabet. -/
theorem classify {w : Word} {s : State} {n : Nat} (len : w.turns.length = n+1)
    (ok : Valid w s) (hw : Highway w s) :
    ∃ p, LeastLag (PosPeriod w s) p ∧
      ((∃ K v, v ≠ (0,0) ∧ ∀ r, Valid w r → Follows w s r →
        Repeats w r K p v ∧ LeastLag (ObsPeriod (machine w n) (encode r n)) p) ∨
      ((∀ m, 0 < m → ∃ r, Valid w r ∧ Follows w s r ∧
        LeastLag (ObsPeriod (machine w n) (encode r n)) (p*m)) ∧
       ∃ r, Valid w r ∧ Follows w s r ∧ ¬ Steady.Highway (machine w n) (encode r n))) := by
  obtain ⟨h⟩ := plan_exists ok hw
  obtain ⟨K,c⟩ := h.clear_exists
  refine ⟨h.p,⟨⟨h.positive,h.v,h.moves,h.N,h.tr⟩,h.minimal⟩,?_⟩
  rcases h.dichotomy len c with ⟨_,rigid⟩ | ⟨_,m,none⟩
  · exact .inl ⟨K,h.v,h.moves,rigid⟩
  · exact .inr ⟨m,none⟩

end TurmiteInterop.Itinerary
