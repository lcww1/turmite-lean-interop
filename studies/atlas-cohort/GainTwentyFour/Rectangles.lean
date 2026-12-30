import GainTwentyFour.Sweep
import GainTwentyFour.Multiple

/-! The horizontal and vertical extremes at moves 109 and 265
force one incompatible site. Starting at move 110 any positive
multiple admits a rectangle in the quadrant of agreement. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open LastFailure.LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option Elab.async false
attribute [local irreducible] walk

variable {s : State}

theorem Candidate.tail (c : Candidate s) : Repeats w s 62 204 band.drift :=
  (c.onsets 62).2.2.mpr (Nat.le_refl _)

theorem Candidate.persist (c : Candidate s) (z : Cell) {t : Nat} (late : 62 ≤ t) :
    agrees s t z ↔ agrees s 62 z := by
  induction late with
  | refl => rfl
  | @step t le ih =>
    rw [← ih]
    obtain ⟨cell,_,phase⟩ := c.tail t le
    unfold agrees
    rw [Nat.add_right_comm t 1 204,next_ink w s (t+204),next_ink w s t,phase,cell,SeedRectangle.slide_one]
    have inj : TurmiteInterop.shift band.drift z = TurmiteInterop.shift band.drift (pos w s t) ↔
        z = pos w s t := by simp [TurmiteInterop.shift,Prod.ext_iff]
    by_cases eq : z = pos w s t
    · rw [ite_eq_left eq,ite_eq_left (inj.mpr eq),eq,← cell]
      exact iff_of_true rfl phase
    rw [ite_eq_right eq,ite_eq_right (mt inj.mp eq)]

private theorem copies (c : Candidate s) {t : Nat} (le : 62 ≤ t) (k : Nat) :
    pos w s (t+204*k) = slide band.drift k (pos w s t) ∧
    dir w s (t+204*k) = dir w s t ∧
    ∀ z, regionNW z → ink w s (t+204*k) (slide band.drift k z) = ink w s t z := by
  induction k with
  | zero => simp [slide]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    obtain ⟨loc,face,_⟩ := c.tail (t+204*k) (by omega)
    have next (z : Cell) : slide band.drift 1 (slide band.drift k z) =
        slide band.drift (k+1) z := next_shift _ _ _
    refine ⟨?_,face.trans ih.2.1,?_⟩
    · rw [loc,ih.1,← SeedRectangle.slide_one,next]
    intro z hz
    have eq := (c.persist _ (by omega : 62 ≤ t+204*k)).mpr
      (c.safe_region _ (forward z hz k))
    rw [← next]
    exact eq.trans (ih.2.2 z hz)

private theorem conflict (c : Candidate s) {t : Nat} (le : 62 ≤ t) (k : Nat) :
    ink w s (t+204*(k+1)) (slide band.drift (k+1) (-169,95)) =
    ink w s (t+204) (slide band.drift 1 (-169,95)) := by
  have inside : regionNW (slide band.drift 1 (-169,95)) := by unfold regionNW; decide +kernel
  have eq := (copies c (by omega : 62 ≤ t+204) k).2.2 _ inside
  rw [show t+204*(k+1)=t+204+204*k by omega,← show
    slide band.drift k (slide band.drift 1 (-169,95)) =
      slide band.drift (k+1) (-169,95) from LastFailure.add_shift _ _ _ _]
  exact eq

def Lag (p : Nat) (d : Cell) := ∃ k, p = 204*(k+1) ∧ d = Itinerary.scale band.drift (k+1)

theorem Candidate.allowed_lag (c : Candidate s) (finite : Painted s)
    {t p : Nat} {d : Cell} (hp : 0 < p) (tr : Translates w s t p d) : Lag p d := by
  obtain ⟨plan,_,len,drift,_⟩ := (c.classification finite).visits
  obtain ⟨m,positive,eq,dEq⟩ := plan.multiples hp tr
  rw [len] at eq
  rw [drift] at dEq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  exact ⟨k,eq,dEq⟩

theorem Candidate.admissible (c : Candidate s) (finite : Painted s)
    {t p : Nat} {d : Cell} (hp : 0 < p) (tr : Repeats w s t p d) : 62 ≤ t ∧ Lag p d := by
  obtain ⟨k,rfl,rfl⟩ := c.allowed_lag finite (t := t) hp (fun i hi => (tr i hi).1)
  have h := (multiples c.tail (by omega : 62 ≤ t+204) k).2.2.mp tr
  exact ⟨(c.onsets t).2.2.mp h,k,rfl,rfl⟩

/-- No positive lag can give a rectangle earlier than 110. The first
shift of the obstructing site is already in the forward-invariant
region, so a longer lag cannot repair the mismatch. -/
theorem Candidate.lower (c : Candidate s) (finite : Painted s)
    {t p : Nat} {d : Cell} {W : Panel} (r : SeedRectangle w s t p d W) : 110 ≤ t := by
  obtain ⟨le,k,rfl,rfl⟩ := c.admissible finite r.positive r.repeats
  apply Nat.le_of_not_lt
  intro early
  have left : pos w s (62+47) = (-169,93) := by
    apply Option.some.inj
    rw [← c.path_at 47 (by decide)]
    decide +kernel
  have high : pos w s (62+203) = (-171,97) := by
    apply Option.some.inj
    rw [← c.path_at 203 (by decide)]
    decide +kernel
  have mem (i : Nat) (lo : t ≤ i) (hi : i < t+204) : W.Inside (pos w s i) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact r.inside j (by omega)
  have a := mem (62+47) (by omega) (by omega)
  have b := mem (62+203) (by omega) (by omega)
  rw [left] at a
  rw [high] at b
  have forced : W.Inside (-169,95) := by simp only [Panel.Inside] at a b ⊢; omega
  have ok := r.agrees _ forced
  have step : slide (Itinerary.scale band.drift (k+1)) 1 (-169,95) =
      slide band.drift (k+1) (-169,95) := by
    simp [slide,TurmiteLean.Highways.Frontier.shift,Itinerary.scale]
  rw [step,conflict c le] at ok
  exact c.marked ((c.persist _ le).mp ok)

/-- From move 110 the ant remains in the quadrant of agreement. -/
theorem Candidate.future (c : Candidate s) (t : Nat) (late : 110 ≤ t) :
    regionNW (pos w s t) := by
  have bound (i : Nat) :
      let z := pos w s (62+i)
      z.1 ≤ -169 ∧ 90 ≤ z.2 ∧ (48 ≤ i → regionNW z) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      dsimp only
      by_cases first : i < 204
      · have ok : ((List.range 204).all fun j =>
          match path[j]? with
          | none => false
          | some z => decide (z.1 ≤ -169 ∧ 90 ≤ z.2 ∧
              (48 ≤ j → z.1 ≤ -170 ∧ 91 ≤ z.2))) = true := by decide +kernel
        have h := List.all_eq_true.mp ok i (List.mem_range.mpr first)
        rw [c.path_at _ first] at h
        unfold regionNW
        exact of_decide_eq_true h
      have h := ih (i-204) (by omega)
      rw [show 62+i=62+(i-204)+204 by omega,(c.tail _ (by omega)).1]
      simp only [regionNW,TurmiteInterop.shift,band] at h ⊢
      omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 62 ≤ t by omega)
  exact (bound i).2.2 (by omega)

private def box (n : Nat) : Panel := ⟨-170-(n:Int),91,n+1,n+1⟩

private theorem covers (c : Candidate s) (t : Nat) (late : 110 ≤ t) (p : Nat) :
    ∃ n, ∀ j, j < p → (box n).Inside (pos w s (t+j)) := by
  induction p with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨n,h⟩ := ih
    let z := pos w s (t+i)
    have now : regionNW z := c.future _ (by omega)
    let m := n + (-170-z.1).toNat + (z.2-91).toNat
    refine ⟨m,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl|lt
    · change (box m).Inside z
      simp only [box,m,Panel.Inside,regionNW] at now ⊢
      omega
    have earlier := h j lt
    simp only [box,m,Panel.Inside] at earlier ⊢
    omega

private theorem scaled (m j : Nat) (z : Cell) :
    slide (Itinerary.scale band.drift m) j z = slide band.drift (j*m) z := by
  simp [slide,TurmiteLean.Highways.Frontier.shift,Itinerary.scale,Int.mul_assoc]

/-- Exact criterion at every lag, displacement and start. The witness
may grow with the lag. -/
theorem Candidate.spectrum (c : Candidate s) (finite : Painted s) (t p : Nat) (d : Cell) :
    (∃ W, SeedRectangle w s t p d W) ↔
    110 ≤ t ∧ ∃ k, p = 204*(k+1) ∧ d = Itinerary.scale band.drift (k+1) := by
  constructor
  · rintro ⟨W,r⟩
    exact ⟨c.lower finite r,(c.admissible finite r.positive r.repeats).2⟩
  rintro ⟨le,k,rfl,rfl⟩
  obtain ⟨n,inside⟩ := covers c _ le (204*(k+1))
  obtain ⟨loc,face,field⟩ := copies c (by omega : 62 ≤ t) (k+1)
  have moves : Itinerary.scale band.drift (k+1) ≠ (0,0) := by
    simp only [Itinerary.scale,band,ne_eq,Prod.mk.injEq]
    omega
  refine ⟨box n,SeedRectangle.of_region (R := regionNW) finite (by omega) moves
    ⟨?_,face⟩ ?_ ?_ ?_ inside⟩
  · rw [loc,← SeedRectangle.slide_one,scaled,Nat.one_mul]
  · intro z hz j
    rw [scaled]; exact forward _ hz _
  · intro z hz
    rw [scaled,Nat.one_mul]
    exact field _ hz
  · intro z hz
    simp only [regionNW,box,Panel.Inside] at hz ⊢
    omega

theorem Candidate.rectangle (c : Candidate s) (finite : Painted s) (t : Nat) :
    (∃ W, SeedRectangle w s t 204 band.drift W) ↔ 110 ≤ t := by
  rw [c.spectrum finite]
  exact ⟨And.left,fun le => ⟨le,0,by decide,by decide⟩⟩

theorem spectrum (n : Fin 729) (t p : Nat) (d : Cell) :
    (∃ W, SeedRectangle w (family n) t p d W) ↔
    110 ≤ t ∧ ∃ k, p = 204*(k+1) ∧ d = Itinerary.scale band.drift (k+1) :=
  (candidate n).spectrum (prepared _).2.1 t p d

theorem rectangle (n : Fin 729) (t : Nat) :
    (∃ W, SeedRectangle w (family n) t 204 band.drift W) ↔ 110 ≤ t :=
  (candidate n).rectangle (prepared _).2.1 t

theorem Candidate.any_rectangle (c : Candidate s) (finite : Painted s) (t : Nat) :
    (∃ p d W, SeedRectangle w s t p d W) ↔ 110 ≤ t := by
  constructor
  · rintro ⟨p,d,W,r⟩
    exact c.lower finite r
  intro le
  exact ⟨204,band.drift,(c.rectangle finite t).mpr le⟩

theorem any_rectangle (n : Fin 729) (t : Nat) :
    (∃ p d W, SeedRectangle w (family n) t p d W) ↔ 110 ≤ t :=
  (candidate n).any_rectangle (prepared _).2.1 t

end AtlasFrontier.GainTwentyFour.Columns
