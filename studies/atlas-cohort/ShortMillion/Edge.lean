import ShortMillion.Diagonal

/-! An explicit seven-symbol sequence along the outer diagonal.
All other cells start blank. The square-index example uses the gap
argument from TurmiteInterop.Classification for this specified board. -/
namespace AtlasFrontier.ShortMillion.Profile
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections Short700.Packets
set_option autoImplicit false

def edge (f : Nat → Nat) : State :=
  {blank with symbols := fun z =>
    if 211 ≤ z.1 ∧ z.1 + z.2 = -16 ∧ z.1 % 42 = 1 then f ((z.1-211)/42).toNat else 0}

theorem edge_at (f : Nat → Nat) (i : Nat) :
    (edge f).symbols (211+42*(i : Int),-227-42*(i : Int)) = f i := by
  simp only [edge]
  split
  · exact congrArg f (by omega)
  · omega

theorem edge_follows {f : Nat → Nat} (ok : ∀ i, f i ∈ [0,1,2,3,4,14,15]) :
    Valid w (edge f) ∧ Follows w blank (edge f) := by
  have fit (z : Cell) : Fits w blank z ((edge f).symbols z) := by
    rcases z with ⟨x,y⟩
    simp only [edge]
    split
    · next h =>
      apply (diagonal x y (by omega) (by omega) _).mpr
      rw [h.2.1]
      rw [allowed,ite_eq_left rfl,ite_eq_right (show x%2 ≠ 0 by omega)]
      exact ok ((x-211)/42).toNat
    exact reference (valid_blank w) _
  have v : Valid w (edge f) := fun z => (fit z).1
  exact ⟨v,(follows_iff (s:=blank) v rfl rfl).mpr fit⟩

private theorem value (f : Nat → Nat) {r : Row} (hr : r ∈ table) (i : Nat) :
    (edge f).symbols (site plan 5 i r.1) = if r.1 = (1,-17) then f i else 0 := by
  have bounds := representative hr
  simp only [edge,site,plan,shift,scale,Prod.ext_iff]
  split <;> split
  · exact congrArg f (by omega)
  · omega
  · omega
  · rfl

/-- The seven-symbol sequence determines all possible observational lags. -/
theorem edge_spectrum {f : Nat → Nat} (ok : ∀ i, f i ∈ [0,1,2,3,4,14,15]) (q : Nat) :
    ObsPeriod (machine w 15) (encode (edge f) 15) q ↔
      ∃ d, 0 < d ∧ q = 18996*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  obtain ⟨v,h⟩ := edge_follows ok
  rw [spectrum v h]
  constructor
  · rintro ⟨d,hd,eq,Q,repeats⟩
    refine ⟨d,hd,eq,Q,fun i hi => ?_⟩
    obtain ⟨n,mem,_⟩ := filled 1 (-16) (by decide) (by decide)
    have a := ((census.eq _ _ _ _ _).mpr (repeats i hi)) _ (census.present mem)
    rw [value f mem,value f mem] at a
    simpa [show (-16 : Int)-1 = -17 by decide] using a
  rintro ⟨d,hd,eq,Q,repeats⟩
  refine ⟨d,hd,eq,Q,fun i hi => (census.eq _ _ _ _ _).mp ?_⟩
  intro k hk
  obtain ⟨r,hr,rfl⟩ := census.row hk
  rw [value f hr,value f hr,repeats i hi]

/-- Put phase one at square-indexed positions of the edge sequence. -/
def mark (i : Nat) : Nat :=
  if (List.range (i+1)).any (fun n => n*n == i) then 1 else 0

theorem mark_iff (i : Nat) : mark i = 1 ↔ ∃ n, n*n = i := by
  unfold mark
  constructor
  · intro h
    split at h
    · next hit =>
      obtain ⟨n,_,test⟩ := List.any_eq_true.mp hit
      exact ⟨n,eq_of_beq test⟩
    · contradiction
  rintro ⟨n,rfl⟩
  apply ite_eq_left
  have := Nat.le_mul_self n
  exact List.any_eq_true.mpr ⟨n,List.mem_range.mpr (by omega),by simp⟩

/-- The only nonzero cells have coordinates (211+42n²,−227−42n²). -/
theorem support (x y : Int) :
    (edge mark).symbols (x,y) ≠ 0 ↔
      ∃ n : Nat, (x,y) = (211+42*((n*n : Nat) : Int),-227-42*((n*n : Nat) : Int)) := by
  constructor
  · intro h
    simp only [edge] at h
    split at h
    · next hit =>
      have eq : mark ((x-211)/42).toNat = 1 := by
        unfold mark at h ⊢
        split at h
        · next hit => exact ite_eq_left hit
        · contradiction
      obtain ⟨n,e⟩ := (mark_iff _).mp eq
      refine ⟨n,?_⟩
      rw [e]
      exact Prod.ext (by simp; omega) (by simp; omega)
    · contradiction
  rintro ⟨n,e⟩
  rw [e,edge_at,(mark_iff _).mpr ⟨n,rfl⟩]
  decide

theorem squares :
    Valid w (edge mark) ∧ Follows w blank (edge mark) ∧
    ∀ q, ¬ ObsPeriod (machine w 15) (encode (edge mark) 15) q := by
  have ok (i) : mark i ∈ [0,1,2,3,4,14,15] := by
    unfold mark
    split <;> decide
  obtain ⟨v,h⟩ := edge_follows ok
  refine ⟨v,h,fun q period => ?_⟩
  obtain ⟨d,hd,_,Q,repeats⟩ := (edge_spectrum ok q).mp period
  let n := Q+d
  have le := Nat.le_mul_self n
  have cutoff : Q ≤ n := by unfold n; omega
  have gap : d ≤ n := by unfold n; omega
  have atSquare : mark (n*n) = 1 := (mark_iff _).mpr ⟨n,rfl⟩
  have eq := (repeats (n*n) (Nat.le_trans cutoff le)).trans atSquare
  obtain ⟨m,hm⟩ := (mark_iff _).mp eq
  by_cases low : m ≤ n
  · have := Nat.mul_le_mul low low
    omega
  have high : n+1 ≤ m := by omega
  have := Nat.mul_le_mul high high
  rw [Nat.succ_mul,Nat.mul_succ] at this
  omega

end AtlasFrontier.ShortMillion.Profile
