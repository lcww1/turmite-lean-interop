import LRPowers.Reads
import LastFailure.Profiles

/-! The same matching region gives two early boxes for the least lag,
and all later boxes at once for all multiples. -/
namespace AtlasFrontier.LRPowers
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale scale_ne)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
attribute [local irreducible] orbit
variable {k S m : Nat} (hk : 0 < k)

theorem field (lo : 10077 ≤ S) (z : Cell) (h : safe z) :
    (orbit (rule k hk) (S+104*m)).symbols (shift drift m z) =
      (orbit (rule k hk) S).symbols z := by
  induction m with
  | zero => simp
  | succ n ih =>
    have once := agreement (events hk) ((matched hk).field _ (forward z h n))
      (S+104*n) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,once,ih]

theorem in_safe {W : Panel} (lo : 10077 ≤ S) (hm : 0 < m)
    (sub : ∀ z, W.Inside z → safe z)
    (cover : ∀ i, i < 104*m → W.Inside (orbit (rule k hk) (S+i)).cell) :
    Rectangle (rule k hk) S (104*m) (scale drift m) W := by
  have e := repeat_observe (events hk) S lo m
  refine of_region (R := safe) (Nat.mul_pos (by decide) hm) (scale_ne (by decide) hm) ?_
    ⟨?_,congrArg Reading.heading e,?_⟩ sub cover
  · intro z hz n
    simpa [scale,shift,Int.natCast_mul,Int.mul_assoc] using forward z hz (n*m)
  · simpa [scale,shift,translate,State.observe] using congrArg Reading.cell e
  · intro z hz
    simpa [scale,shift] using field hk (m := m) lo z hz

def doubled := path ++ path.map (shift drift 1)

private theorem span {l u : Nat} {W : Panel}
    (test : (slice doubled l u).all (fun z => decide (W.Inside z)) = true)
    (sub : ∀ z, W.Inside z → safe z)
    (lo : 10077+l ≤ S) (hi : S+104 ≤ 10077+u) (hu : u ≤ 208) :
    Good (rule k hk) S 104 drift := by
  have two : Path (rule k hk) 10077 208 doubled := (walk hk).twice (events hk)
  refine ⟨W,in_safe hk (m := 1) (by omega) (by decide) sub ?_⟩
  intro i hi'
  have j : S+i-10077 < doubled.length := by rw [two.1]; omega
  apply of_decide_eq_true
  exact List.all_eq_true.mp test _ (slice_mem.mpr
    ⟨_,j,by omega,by omega,by rw [two.2,show 10077+(S+i-10077)=S+i by omega]⟩)

theorem early (lo : 10077 ≤ S) (hi : S < 10153) : Good (rule k hk) S 104 drift := by
  by_cases firstPart : S < 10079
  · refine span hk (l := 0) (u := 105) (W := firstBox) (by decide +kernel)
      ?_ (by omega) (by omega) (by decide)
    intro z h; simp only [Panel.Inside,firstBox,safe] at *; omega
  refine span hk (l := 2) (u := 179) (W := nextBox) (by decide +kernel)
    ?_ (by omega) (by omega) (by decide)
  intro z h; simp only [Panel.Inside,nextBox,safe] at *; omega

theorem tail_bounds (t : Nat) (lo : 10077 ≤ t) :
    let z := (orbit (rule k hk) t).cell
    18 ≤ z.1 + z.2 ∧ (10181 ≤ t → 17 ≤ z.1 ∧ z.2 ≤ 7) := by
  let n := (t-10077)/104
  let i := (t-10077)%104
  have hi : i < 104 := by unfold i;omega
  have eq : t = 10077+(104*n+i) := by unfold n i;omega
  have ht : 10181 ≤ t → 1 ≤ n := by omega
  have b := (first hk).inside i hi
  have sum : 18 ≤ (orbit (rule k hk) (10077+i)).cell.1 +
      (orbit (rule k hk) (10077+i)).cell.2 := by
    have len : i < path.length := by rw [(walk hk).1]; exact hi
    have test : (path.all fun z => decide (18 ≤ z.1+z.2)) = true := by decide +kernel
    rw [← (walk hk).2 i len]
    exact of_decide_eq_true (List.all_eq_true.mp test _ (List.getElem_mem len))
  dsimp only
  rw [eq,((first hk).propagate_all n i (by omega)).cell]
  simp only [Panel.Inside,firstBox,shift] at b ⊢
  omega

theorem late (lo : 10181 ≤ S) (hm : 0 < m) :
    Good (rule k hk) S (104*m) (scale drift m) := by
  obtain ⟨W,w⟩ := hull_exists (rule k hk) S (Nat.mul_pos (by decide : 0 < 104) hm)
  let Q := fun z : Cell => 17 ≤ z.1 ∧ z.2 ≤ 7
  have closed : BoxClosed Q := by
    intro a b c e z ha hb hc he hz
    unfold Q at *
    unfold Between at hz
    omega
  have inside := w.minimal Q closed
    (fun i _ => (tail_bounds hk (S+i) (by omega)).2 (by omega))
  refine ⟨W,in_safe hk (by omega) hm ?_ w.cover⟩
  intro z hz
  have q := inside z hz
  unfold Q at q
  unfold safe; omega

end AtlasFrontier.LRPowers
