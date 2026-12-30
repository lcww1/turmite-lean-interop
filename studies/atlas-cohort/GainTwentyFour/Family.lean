import GainTwentyFour.Approach

/-! A finite family with independent choices on the column of right turns.
The entire exterior is blank here. The necessity and sufficiency result
in Approach also permits arbitrary exterior marks outside the guard. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop Probe
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

abbrev Assignment := Fin 6 → Fin 7
abbrev Code := Fin 6 → Fin 3

def atRow (i : Fin 6) : Cell := (-168,94+(i.val:Int))

def board (a : Assignment) (z : Cell) : Nat :=
  if h : z.1 = -168 ∧ 94 ≤ z.2 ∧ z.2 ≤ 99 then
    (a ⟨(z.2-94).toNat,by omega⟩).val
  else if region z then digit z else 0

def seed (a : Assignment) : State := ⟨top.cell,top.face,board a⟩

theorem on_stripe (a : Assignment) (i : Fin 6) :
    (seed a).symbols (atRow i) = (a i).val := by
  show board a _ = _
  rw [board,dite_eq_left (by simp [atRow];omega)]
  congr 2
  apply Fin.ext
  simp [atRow]
  omega

theorem stripe_mem (z : Cell) : z ∈ stripe ↔ ∃ i, z = atRow i := by
  have ok : (List.finRange 6).map atRow = stripe.reverse := by decide +kernel
  rw [← List.mem_reverse,← ok,List.mem_map]
  simp [eq_comm]

theorem prepared (a : Assignment) :
    Valid w (seed a) ∧ Painted (seed a) ∧ Early (seed a) ∧ Digits (seed a) := by
  have inRow (z : Cell) (h : z.1 = -168 ∧ 94 ≤ z.2 ∧ z.2 ≤ 99) : z ∈ stripe :=
    (stripe_mem z).mpr ⟨⟨(z.2-94).toNat,by omega⟩,Prod.ext h.1 (by simp [atRow]; omega)⟩
  refine ⟨?_,⟨sample ++ stripe,?_⟩,⟨rfl,?_⟩,?_⟩
  · intro z
    change board a z < 7
    unfold board
    split
    · exact Fin.isLt _
    split
    · have ok : (sample.all fun z => decide (digit z < 7)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp ok z ((sampled z).mpr (by assumption)))
    decide
  · intro z hz
    simp only [List.mem_append,sampled,not_or] at hz
    simp [seed,board,show ¬ (z.1 = -168 ∧ 94 ≤ z.2 ∧ z.2 ≤ 99) from
      fun h => hz.2 (inRow z h),hz.1]
  · intro z hz
    simp only [allow,decide_eq_false_iff_not,not_or] at hz
    simp [seed,board,show z.1 ≠ -168 by omega,hz.2.2]
  · intro z hz
    have hr := (sampled z).mp hz
    have off : z.1 ≠ -168 := by unfold region at hr; omega
    simp [seed,board,off,hr]

theorem test (a : Assignment) : Target (walk w (seed a) 62) ↔ ∀ i, right (a i).val := by
  obtain ⟨valid,_,ready,data⟩ := prepared a
  rw [target_iff ready valid,and_iff_right data]
  constructor
  · intro h i
    rw [← on_stripe]
    exact h _ ((stripe_mem _).mpr ⟨i,rfl⟩)
  · intro h z hz
    obtain ⟨i,rfl⟩ := (stripe_mem z).mp hz
    rw [on_stripe]
    exact h i

def value (i : Fin 3) : Fin 7 := if i = 0 then 2 else if i = 1 then 3 else 6

def column (c : Code) : Assignment := fun i => value (c i)

def readCode (n : Fin 729) : Code :=
  fun i => ⟨(n.val / 3^i.val)%3,Nat.mod_lt _ (by decide)⟩

def writeCode (c : Code) : Fin 729 :=
  ⟨(c 0).val+3*(c 1).val+9*(c 2).val+27*(c 3).val+81*(c 4).val+243*(c 5).val,
   by omega⟩

theorem roundtrip (n : Fin 729) : writeCode (readCode n) = n := by
  apply Fin.ext
  change (n.val/1)%3 + 3*((n.val/3)%3) + 9*((n.val/9)%3) +
    27*((n.val/27)%3) + 81*((n.val/81)%3) + 243*((n.val/243)%3) = n.val
  omega

theorem exhaustive (c : Code) : readCode (writeCode c) = c := by
  funext i
  apply Fin.ext
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [readCode,writeCode,show (3:Nat)^(3:Fin 6).val = 27 by decide,
      show (3:Nat)^(4:Fin 6).val = 81 by decide,show (3:Nat)^(5:Fin 6).val = 243 by decide] <;> omega

def family (n : Fin 729) := seed (column (readCode n))

theorem distinct {n m : Fin 729} (eq : family n = family m) : n = m := by
  have same : readCode n = readCode m := by
    funext i
    have inj : ∀ i j, (value i).val = (value j).val → i = j := by decide +kernel
    apply inj
    have h := congrArg (fun s => s.symbols (atRow i)) eq
    simpa only [family,on_stripe,column] using h
  rw [← roundtrip n,same,roundtrip m]

theorem enters (n : Fin 729) : Target (walk w (family n) 62) := by
  apply (test _).mpr
  have h : ∀ i, right (value i).val := by decide +kernel
  exact fun _ => h _

/-- Of the seven possible phases independently assigned to each of
the six sites, exactly the 729 members of this family reach the target. -/
theorem exactly (a : Assignment) :
    Target (walk w (seed a) 62) ↔ ∃ n, seed a = family n := by
  constructor
  · intro hit
    have select : ∀ j : Fin 7, right j.val → ∃ i, j = value i := by decide +kernel
    have h (i : Fin 6) := select (a i) ((test _).mp hit i)
    let c : Code := fun i => (h i).choose
    refine ⟨writeCode c,?_⟩
    rw [family,exhaustive]
    exact congrArg seed (funext fun i => (h i).choose_spec)
  rintro ⟨n,eq⟩
  rw [eq]
  exact enters n

end AtlasFrontier.GainTwentyFour.Columns
