module

public import TurmiteInterop.VisitMass

/-! # The minimum number of offset comparisons

The length test leaves a finite list of candidate proper periods.
A mismatch at offset k excludes every candidate dividing k. The maximal
candidates under divisibility have to be addressed separately. Count
comparisons here, independently of how many sites their residues require.
-/
@[expose] public section
namespace TurmiteInterop.Itinerary.Residue
set_option autoImplicit false

/-- The block has P departures and its full drift is d steps of g. -/
def candidates (d P : Nat) : List Nat :=
  (List.range d).filter fun t => decide (0 < t ∧ t ∣ d ∧ d ∣ t*P)

/-- Maximal under divisibility, not numerical order. -/
def maxima (d P : Nat) : List Nat :=
  let ts := candidates d P
  ts.filter fun t => ts.all fun u => decide (t ∣ u → t = u)

/-- A mismatch at any multiple of d is impossible. We allow redundant
list entries, but only count proper offsets as evidence. -/
def Covers (d P : Nat) (offsets : List Nat) : Prop :=
  ∀ t ∈ candidates d P, ∃ k ∈ offsets, t ∣ k ∧ ¬d ∣ k

variable {d P t : Nat} {offsets : List Nat}

theorem candidate : t ∈ candidates d P ↔ t < d ∧ 0 < t ∧ t ∣ d ∧ d ∣ t*P := by
  simp [candidates]

theorem maximal : t ∈ maxima d P ↔ t ∈ candidates d P ∧
    ∀ u ∈ candidates d P, t ∣ u → t = u := by
  simp only [maxima,List.mem_filter,List.all_eq_true,decide_eq_true_eq]

theorem dominated {t : Nat} (h : t ∈ candidates d P) : ∃ u ∈ maxima d P, t ∣ u := by
  by_cases top : ∀ u ∈ candidates d P, t ∣ u → t = u
  · exact ⟨t,maximal.mpr ⟨h,top⟩,Nat.dvd_refl _⟩
  simp only [Classical.not_forall] at top
  obtain ⟨u,mem,dvd,ne⟩ := top
  have le := Nat.le_of_dvd (candidate.mp mem).2.1 dvd
  have bound := (candidate.mp mem).1
  obtain ⟨v,hv,uv⟩ := dominated mem
  exact ⟨v,hv,Nat.dvd_trans dvd uv⟩
termination_by d-t
decreasing_by omega

/-- Every choice of offsets must realize each maximal candidate as a gcd.
This criterion also suffices. -/
theorem covers_iff :
    Covers d P offsets ↔ maxima d P ⊆ offsets.map (Nat.gcd d) := by
  constructor
  · intro checks x hx
    obtain ⟨mem,top⟩ := maximal.mp hx
    obtain ⟨k,inList,dvd,ne⟩ := checks _ mem
    obtain ⟨lt,pos,full,mass⟩ := candidate.mp mem
    have le := Nat.gcd_le_left k (show 0 < d by omega)
    have small : Nat.gcd d k < d := by
      exact Nat.lt_of_le_of_ne le (fun he => ne (Nat.gcd_eq_left_iff_dvd.mp he))
    have dx := Nat.dvd_gcd full dvd
    have g : Nat.gcd d k ∈ candidates d P := candidate.mpr
      ⟨small,Nat.gcd_pos_of_pos_left _ (by omega),Nat.gcd_dvd_left _ _,
        Nat.dvd_trans mass (Nat.mul_dvd_mul_right dx P)⟩
    exact List.mem_map.mpr ⟨k,inList,(top _ g dx).symm⟩
  intro sub x mem
  obtain ⟨u,top,dvd⟩ := dominated mem
  obtain ⟨k,inList,eq⟩ := List.mem_map.mp (sub top)
  refine ⟨k,inList,Nat.dvd_trans dvd (eq ▸ Nat.gcd_dvd_right d k),?_⟩
  intro full
  have := Nat.gcd_eq_left_iff_dvd.mpr full
  have := (candidate.mp (maximal.mp top).1).1
  omega

/-- The maximal divisors themselves attain the least possible number of
comparisons within this divisibility test. No primality oracle is used. -/
theorem optimal (d P : Nat) : Covers d P (maxima d P) ∧
    ∀ ks, Covers d P ks → (maxima d P).length ≤ ks.length := by
  constructor
  · intro t h
    obtain ⟨u,hu,dvd⟩ := dominated h
    have ⟨lt,pos,_⟩ := candidate.mp (maximal.mp hu).1
    exact ⟨u,hu,dvd,fun big => Nat.not_le_of_gt lt (Nat.le_of_dvd pos big)⟩
  intro ks h
  have nd : (maxima d P).Nodup :=
    (List.nodup_range.sublist (List.filter_sublist (p:=_) (l:=List.range d))).sublist
      List.filter_sublist
  simpa using List.Nodup.length_le_of_subset nd (covers_iff.mp h)

/-- Supply just one actual mismatch for each maximal candidate. -/
theorem count_period_of_maxima {v g : Cell} {xs : List Cell}
    (disp : scale g d = v) (moves : v ≠ (0,0))
    (tests : ∀ t ∈ maxima d xs.length, ∃ k z b, t ∣ k ∧
      visits xs v z % b ≠ visits xs v (shift (scale g k) z) % b)
    (n : Nat) : Preserves (visits xs v) g n ↔ d ∣ n := by
  apply count_period_of_mass disp moves
  intro t pos dvd lt mass
  obtain ⟨u,hu,le⟩ := dominated (candidate.mpr ⟨lt,pos,dvd,mass⟩)
  obtain ⟨k,z,b,div,ne⟩ := tests u hu
  exact ⟨k,z,b,Nat.dvd_trans le div,ne⟩

/-- Even if the moduli and sites vary, a list discharging the comparison
premise of `count_period_of_mass` must have at least this many entries. -/
theorem comparison_bound {v g : Cell} {xs : List Cell}
    (disp : scale g d = v) (moves : v ≠ (0,0))
    (tests : ∀ t ∈ candidates d xs.length, ∃ k ∈ offsets, t ∣ k ∧
      ∃ z b, visits xs v z % b ≠ visits xs v (shift (scale g k) z) % b) :
    (maxima d xs.length).length ≤ offsets.length := by
  have full : Preserves (visits xs v) g d := by
    intro z
    have key := driftKey_shift moves z 1
    rw [show scale v 1 = v by simp [scale]] at key
    unfold visits
    rw [disp,key]
  apply (optimal _ _).2
  intro t ht
  obtain ⟨k,hk,q,z,b,diff⟩ := tests t ht
  refine ⟨k,hk,q,?_⟩
  rintro ⟨m,rfl⟩
  exact diff (congrArg (· % b) (full.multiple m z))

end TurmiteInterop.Itinerary.Residue
