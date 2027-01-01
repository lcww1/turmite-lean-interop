import Short62.Spectrum
import GapBlank.Boundary

/-! An agreement test for all lag multiples, for either sign of each
drift coordinate. A zero coordinate gives a strip instead of a quadrant.
The proof checks the existing conflict inventory and only a specified
part of the stored snapshot at the observational onset. -/
namespace AtlasFrontier.Short3000
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure Rectangle
open TurmiteInterop.Replay
open TurmiteInterop.Itinerary (scale)
open Short62
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The smallest axis-aligned region closed under the drift and
containing the panel. If a component vanishes, retain both bounds. -/
def corridor (d : Cell) (U : Panel) (z : Cell) :=
  (0 ≤ d.1 → U.west ≤ z.1) ∧ (d.1 ≤ 0 → z.1 < U.west+U.width) ∧
  (0 ≤ d.2 → U.south ≤ z.2) ∧ (d.2 ≤ 0 → z.2 < U.south+U.height)

instance (d : Cell) (U : Panel) (z : Cell) : Decidable (corridor d U z) := by
  unfold corridor
  infer_instance

variable {d z : Cell} {U : Panel}

theorem forward (h : corridor d U z) (n : Nat) : corridor d U (shift d n z) := by
  have plus (x : Int) (hx : 0 ≤ x) := Int.mul_nonneg (Int.natCast_nonneg n) hx
  have minus (x : Int) (hx : x ≤ 0) := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx
  simp only [corridor,shift] at *
  exact ⟨fun a => by have := plus _ a; omega,fun a => by have := minus _ a; omega,
    fun a => by have := plus _ a; omega,fun a => by have := minus _ a; omega⟩

theorem closed : BoxClosed (corridor d U) := by
  intro a b c e z ha hb hc he hz
  unfold Between at hz
  unfold corridor at *
  omega

/-- Once all subsequent departures stay in a forward-closed region
where the first two configurations agree after translation, every
positive multiple works on the exact hull. -/
theorem powered {w : Word} {T p E : Nat} {R : Cell → Prop}
    (tr : Translation.Events w d p T) (hp : 0 < p) (moves : d ≠ (0,0))
    (box : BoxClosed R) (fwd : ∀ z, R z → ∀ n, R (shift d n z))
    (active : ∀ t, E ≤ t → R (orbit w t).cell)
    (agree : ∀ z, R z → (orbit w (T+p)).symbols (shift d 1 z) = (orbit w T).symbols z)
    {S m : Nat} (lo : T ≤ S) (late : E ≤ S) (hm : 0 < m) :
    Good w S (p*m) (scale d m) := by
  have fields (n : Nat) (z : Cell) (hz : R z) :
      (orbit w (S+p*n)).symbols (shift d n z) = (orbit w S).symbols z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← next_shift,
        agreement tr (agree _ (fwd z hz n)) _ (by omega),ih]
  have pos := Nat.mul_pos hp hm
  obtain ⟨V,hull⟩ := hull_exists w S pos
  have e := repeat_observe tr S lo m
  refine ⟨V,of_region (R := R) pos (TurmiteInterop.Itinerary.scale_ne moves hm) ?_
    ⟨?_,congrArg Reading.heading e,?_⟩
    (hull.minimal R box (fun i _ => active (S+i) (by omega))) hull.cover⟩
  · intro z hz n
    simpa [scale,shift,Int.natCast_mul,Int.mul_assoc] using fwd z hz (n*m)
  · simpa [scale,shift,translate,State.observe] using congrArg Reading.cell e
  · intro z hz
    simpa [scale,shift] using fields m z hz

/-- Check the local conflict list, the first departure in each
residue class after the threshold and the remaining tape in the region. -/
def clear (c : Claim) (f : Frame) (s : Snapshot) (U P B : Panel) (D xs : List Cell) :=
  (D.all fun z => decide (¬ corridor c.drift U z)) &&
  (xs.all fun z => decide (B.Inside z)) &&
  (xs.zipIdx.all fun e =>
    decide (corridor c.drift U (shift c.drift ((c.delay+c.lag-1-e.2)/c.lag) e.1))) &&
  (P.cells.all fun z => decide (¬ corridor c.drift U z ∨ f.read s.board z = 0 ∨ B.Inside z))

def Simultaneous (c : Claim) := ∀ S q v, Good c.word S q v ↔
  c.atBox ≤ S ∧ 0 < q ∧ c.lag ∣ q ∧ v = scale c.drift (q/c.lag)

/-- Verify all positive multiples from the first successful start.
The panel P covers the part of the stored frame intersecting the region. -/
theorem clear_spectrum {c : Claim} {P B : Panel} {D xs : List Cell}
    {f : Frame} {s : Snapshot} (e : Proved c)
    (seg : f.Segment (ant c.band) initial s c.obs)
    (inv : Inventory c.word c.obs c.lag c.drift B D) (walk : Path c.word c.obs c.lag xs)
    (covers : ∀ z, corridor c.drift U z → f.Inside z → P.Inside z)
    (back : ∀ z, corridor c.drift U z → B.Inside (shift c.drift 1 z) → B.Inside z)
    (ok : clear c f s U P B D xs = true) : Simultaneous c := by
  simp only [clear,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨conflicts,visits⟩,later⟩,tape⟩ := ok
  have inside (i : Nat) (hi : i < c.lag) : B.Inside (orbit c.word (c.obs+i)).cell := by
    have h : i < xs.length := by rw [walk.1];exact hi
    rw [← walk.2 i h]
    exact visits _ (List.getElem_mem h)
  have active (t : Nat) (ht : c.atBox ≤ t) : corridor c.drift U (orbit c.word t).cell := by
    unfold Claim.atBox at ht
    let i := (t-c.obs)%c.lag
    let k := (t-c.obs)/c.lag
    have hi : i < c.lag := Nat.mod_lt _ e.positive
    have eq : t = c.obs+i+c.lag*k := by
      have := Nat.mod_add_div (t-c.obs) c.lag
      unfold i k
      omega
    have h : i < xs.length := by rw [walk.1];exact hi
    have hm : i < xs.zipIdx.length := by rw [List.length_zipIdx];exact h
    have q := later _ (List.getElem_mem hm)
    rw [List.getElem_zipIdx] at q
    simp only [Nat.zero_add,walk.2] at q
    let j := (c.delay+c.lag-1-i)/c.lag
    have le : j ≤ k := by
      have bound : c.delay+c.lag-1-i < (k+1)*c.lag := by rw [Nat.succ_mul,Nat.mul_comm k];omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul e.positive).mpr bound)
    have pos : (orbit c.word (c.obs+i+c.lag*k)).cell = shift c.drift k (orbit c.word (c.obs+i)).cell :=
      congrArg Reading.cell (repeat_observe e.events (c.obs+i) (by omega) k)
    rw [eq,pos]
    change corridor c.drift U (shift c.drift k _)
    rw [show k=k-j+j by omega,← add_shift]
    exact forward q _
  have outside (z : Cell) (here : corridor c.drift U z) (off : ¬ B.Inside z) :
      (orbit c.word c.obs).symbols z = 0 := by
    change (orbit c.band.word c.obs).symbols z = 0
    rw [(Comparison.state_at seg).2.2]
    by_cases h : f.Inside z
    · exact ((tape _ (P.covers (covers z here h))).resolve_left (fun no => no here)).resolve_right off
    · exact ite_eq_right h
  have agree (z : Cell) (here : corridor c.drift U z) :
      (orbit c.word (c.obs+c.lag)).symbols (shift c.drift 1 z) =
        (orbit c.word c.obs).symbols z := by
    by_cases hz : B.Inside z
    · exact Classical.byContradiction fun bad =>
        conflicts _ ((inv z ⟨z,0,hz,by simp⟩).mpr bad) here
    have off : ¬ B.Inside (shift c.drift 1 z) := fun h => hz (back z here h)
    have fixed (j : Nat) (hj : j ≤ c.lag) :
        (orbit c.word (c.obs+j)).symbols (shift c.drift 1 z) =
          (orbit c.word c.obs).symbols (shift c.drift 1 z) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have ne : shift c.drift 1 z ≠ (orbit c.word (c.obs+j)).cell := by
          intro eq
          exact off (eq.symm ▸ inside j hj)
        rw [Nat.add_succ,orbit,step]
        simp only [ne,ite_false,ih (by omega)]
    rw [fixed _ (by omega),outside z here hz,outside _ (forward here 1) off]
  intro S q v
  constructor
  · intro yes
    obtain ⟨_,m,_,rfl,rfl⟩ := (e.observations yes.choose_spec.positive).mp yes.choose_spec.readings
    exact ⟨(e.any_rectangle S).mp ⟨_,_,yes⟩,yes.choose_spec.positive,⟨m,rfl⟩,
      by rw [Nat.mul_div_cancel_left _ e.positive]⟩
  rintro ⟨late,pos,div,rfl⟩
  have eq := Nat.mul_div_cancel' div
  have hm : 0 < q/c.lag := by apply Nat.pos_of_mul_pos_left (a := c.lag);rwa [eq]
  have lo : c.obs ≤ S := by unfold Claim.atBox at late; omega
  have yes := powered e.events e.positive e.moves closed (fun _ => forward) active agree lo late hm
  rwa [eq] at yes

end AtlasFrontier.Short3000
