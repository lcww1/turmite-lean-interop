import GainTwentyFour.Onsets

/-! Even with arbitrary markings in the rest of the plane, the successful
guarded approaches give exactly 729 distinct observation sequences. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536
attribute [local irreducible] walk

variable {s u : State}

private theorem cycle {a b m : Nat} (ha : a < m) (hb : b < m) :
    (a+1)%m = (b+1)%m ↔ a = b := by
  constructor
  · intro eq
    rcases Nat.lt_or_eq_of_le (show a+1 ≤ m by omega) with lt | same
    · rw [Nat.mod_eq_of_lt lt] at eq
      rcases Nat.lt_or_eq_of_le (show b+1 ≤ m by omega) with lt' | same'
      · rw [Nat.mod_eq_of_lt lt'] at eq
        omega
      rw [same',Nat.mod_self] at eq
      omega
    rw [same,Nat.mod_self] at eq
    rcases Nat.lt_or_eq_of_le (show b+1 ≤ m by omega) with lt' | same'
    · rw [Nat.mod_eq_of_lt lt'] at eq
      omega
    omega
  · rintro rfl
    rfl

/-- For any two valid tapes with a common path, each original phase
difference survives. This includes the case of a wrap through zero. -/
theorem persistent {v : Word} (a : Valid v s) (b : Valid v u)
    (same : ∀ i, pos v s i = pos v u i) (i : Nat) (z : Cell) :
    ink v s i z = ink v u i z ↔ s.symbols z = u.symbols z := by
  induction i with
  | zero => simp only [ink,walk]
  | succ i ih =>
    rw [next_ink,next_ink,← same]
    by_cases eq : z = pos v s i
    · rw [ite_eq_left eq,ite_eq_left eq,cycle (read_valid a i) (read_valid b i)]
      change ink v s i (pos v s i) = ink v u i (pos v u i) ↔ _
      rw [← eq,← same,← eq,ih]
    rw [ite_eq_right eq,ite_eq_right eq,ih]

theorem Candidate.persistent (c : Candidate s) (d : Candidate u) (i : Nat) (z : Cell) :
    ink w s i z = ink w u i z ↔ s.symbols z = u.symbols z :=
  Columns.persistent c.valid d.valid (fun j => congrArg Probe.Pose.cell (c.same d j).1) i z

/-- The full tapes of distinct representatives never coincide. -/
theorem separate {m n : Fin 729} (diff : m ≠ n) (i : Nat) :
    (walk w (family m) i).symbols ≠ (walk w (family n) i).symbols := by
  intro h
  have same : (family m).symbols = (family n).symbols :=
    funext fun z => ((candidate m).persistent (candidate n) i z).mp (congrFun h z)
  exact diff (distinct (State.mk.injEq .. |>.mpr ⟨rfl,rfl,same⟩))

/-- The full observation sequence is fixed by the six initial right phases.
The converse uses their six distinct recording times. -/
theorem Candidate.agree_iff (c : Candidate s) (d : Candidate u) :
    (∀ i, old w s i = old w u i) ↔ (∀ z ∈ stripe, s.symbols z = u.symbols z) := by
  constructor
  · intro same z mem
    obtain ⟨i,rfl⟩ := (stripe_mem z).mp mem
    rw [← c.recorded,← d.recorded,same]
  intro agree i
  by_cases late : 12 ≤ i
  · exact (c.same d i).2 late
  have sites : ∀ k : Fin 12, site k ∈ stripe ∨ allow (site k) = false := by decide +kernel
  rw [c.old_at i (by omega),d.old_at i (by omega)]
  rcases (sites ⟨i,by omega⟩ : site i ∈ stripe ∨ allow (site i) = false) with mem|off
  · exact agree _ mem
  rw [c.early.clear _ off,d.early.clear _ off]

def Represents (s : State) (n : Fin 729) :=
  ∀ i, Probe.pose (walk w s i) = Probe.pose (walk w (family n) i) ∧
    old w s i = old w (family n) i

/-- Every successful approach has exactly one finite representative with
the same entire sequence of poses and readings. -/
theorem Candidate.representative (c : Candidate s) :
    ∃ n, Represents s n ∧ ∀ m, Represents s m → m = n := by
  let a : Assignment := fun i => ⟨s.symbols (atRow i),c.valid _⟩
  have yes : Right s := ((target_iff c.early c.valid).mp c.hit).2
  have hit := (test a).mpr (fun i => yes _ ((stripe_mem _).mpr ⟨i,rfl⟩))
  obtain ⟨n,eq⟩ := (exactly a).mp hit
  have readings : ∀ i, old w s i = old w (family n) i := by
    apply (c.agree_iff (candidate n)).mpr
    intro z mem
    obtain ⟨i,rfl⟩ := (stripe_mem z).mp mem
    rw [← eq,on_stripe]
  refine ⟨n,fun i => ⟨(c.same (candidate n) i).1,readings i⟩,?_⟩
  intro m same
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,_,ne⟩ := distinguished diff
  exact ne ((same i).2.symm.trans (readings i))

end AtlasFrontier.GainTwentyFour.Columns
