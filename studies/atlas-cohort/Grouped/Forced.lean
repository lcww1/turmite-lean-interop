import Grouped.Recover

/-! A second test uses one *exact* singleton already certified by the
period scan. A residue on the other side gives a lower bound. Once this
bound forces phase zero, the two fixed-site statuses differ, even if
the larger count has wrapped. -/
namespace AtlasFrontier.Grouped
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
open Short1600.Spatial
set_option autoImplicit false

/-- Read the multiplicity of a specified drift class from a scan. -/
theorem multiplicity (r : Short16.Entry) (z : Cell) {m : Nat}
    {parts : List LastFailure.Profile}
    (scan : Short350.Pieces.Scan r.c (driftKey r.c.drift z) 0 r.c.lag m parts) :
    amount (plan r) z = m := by
  obtain ⟨_, _, xs, walk, count⟩ := scan
  have eq : xs = (List.range r.c.lag).map fun i =>
      pos (ant r.c.band) blank (r.c.obs+i) := by
    apply List.ext_getElem
    · simp [walk.1]
    intro i _ _
    rw [List.getElem_map, List.getElem_range, walk.2]
    have link := TurmiteLean.Highways.Frontier.run_orbit r.c.word 0 (r.c.obs+i)
    rw [Nat.zero_add] at link
    exact (congrArg TurmiteLean.Highways.State.cell link).symm.trans
      (physical r.c.word TurmiteLean.Highways.blank _).symm
  rw [eq] at count
  change ((block (pos (ant r.c.band) blank) r.c.obs r.c.lag).map
    (driftKey r.c.drift)).count (driftKey r.c.drift z) = m
  rw [block, List.map_reverse, List.count_reverse]
  exact count

variable {w : Word} {m n : Nat}

theorem fixed_mono (h : fixed w m = true) (le : m ≤ n) : fixed w n = true := by
  simp only [fixed, Short1600.Spatial.palette, Short19.phases, List.all_eq_true, List.mem_filter,
    decide_eq_true_eq] at h ⊢
  intro a ha
  exact h a ⟨ha.1,fun i => ha.2 (Fin.castLE le i)⟩

/-- A fixed-site mismatch at each test shift rules out any drop in
count, phase or fixed-site period. -/
theorem no_reduction {p : Plan w blank} {g z : Cell} {d : Nat}
    {tests : List Nat} (disp : scale g d = p.v) (positive : 0 < d)
    (complete : covers d tests = true)
    (one : amount p z = 1) (free : fixed w 1 = false) (cut : fixed w m = true)
    (large : ∀ k ∈ tests, m ≤ amount p (move g k z) % w.turns.length) :
    Levels p g d d d := by
  obtain ⟨a,b,c,pa,pb,pc,q⟩ := spectra disp
  obtain ⟨cb,ba,ad⟩ := q.chain disp
  have cd := Nat.dvd_trans cb (Nat.dvd_trans ba ad)
  have clash : ∀ k ∈ tests, ¬ Stable p g (fixed w) k := by
    intro k mem stable
    have right := fixed_mono cut (Nat.le_trans (large _ mem) (Nat.mod_le _ _))
    have same := stable z
    rw [one, free, right] at same
    contradiction
  have dc := (characterize positive ((q.sites d).mpr cd) complete clash c).mp
    ((q.sites c).mpr (Nat.dvd_refl _))
  have eqC := Nat.dvd_antisymm cd dc
  have eqB := Nat.dvd_antisymm (Nat.dvd_trans ba ad) (Nat.dvd_trans dc cb)
  have eqA := Nat.dvd_antisymm ad (Nat.dvd_trans dc (Nat.dvd_trans cb ba))
  rw [eqA, eqB, eqC] at q
  exact levels_iff.mpr q

end AtlasFrontier.Grouped
