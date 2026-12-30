import LRPowers.Conflicts

/-! Exact starts of McNamara rectangles from blank, simultaneously in
the power of LR, the lag and the displacement. All times are measured
in physical moves. Endpoints of half-open intervals are excluded. -/
namespace AtlasFrontier.LRPowers
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
open TurmiteInterop.Itinerary (scale)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000
attribute [local irreducible] orbit
variable {k S m : Nat} {W : Panel} (hk : 0 < k)

private theorem excludes {w : Word} {z : Cell}
    (r : Rectangle w S (104*m) (scale drift m) W) (c : Conflict w S m z) :
    ¬ W.Inside z := by
  intro h
  apply c
  have e := (r.propagate_all 1 0 (Nat.zero_le _)).field z ⟨_,0,h,by simp⟩
  simpa [shift,scale] using e

private def previous := (Tally.trace grid root 104 at9977).getD []

private theorem edges :
    (orbit (rule k hk) 10048).cell = (16,2) ∧
    (orbit (rule k hk) 10076).cell = (14,8) ∧
    (orbit (rule k hk) 10136).cell = (20,2) ∧
    (orbit (rule k hk) 10180).cell = (16,6) ∧
    (orbit (rule k hk) 10256).cell = (20,-2) := by
  have before : Path (rule k hk) 9977 104 previous :=
    count9977.trace_sound (by decide +kernel) k hk
  have both : Path (rule k hk) 10077 208 doubled := (walk hk).twice (events hk)
  exact ⟨(before.2 71 (by decide +kernel)).symm.trans (by decide +kernel),
    (count10076.state k hk).1,
    (both.2 59 (by decide +kernel)).symm.trans (by decide +kernel),
    (count10180.state k hk).1,
    (both.2 179 (by decide +kernel)).symm.trans (by decide +kernel)⟩

/-- The root has an earlier observation onset. The mark at (14,5)
keeps it from acquiring a rectangle any earlier than the proper powers. -/
theorem no_earlier (hm : 0 < m)
    (r : Rectangle (rule k hk) S (104*m) (scale drift m) W) : 10077 ≤ S := by
  have lo := ((observations hk r.positive).mp r.readings).1
  by_cases one : k=1
  · subst k
    by_cases early : S < 10077
    · have c := (inventory hk hm lo (z := (14,5)) (by unfold quadrant; decide)).mpr
        (by unfold sites;rw [ite_eq_left rfl];split <;> decide +kernel)
      change 9977 ≤ S at lo
      obtain ⟨a,b,d,_⟩ := edges hk
      have top := r.contains_time (i := 10076) (by omega) (by omega)
      rw [b] at top
      apply False.elim
      apply excludes r c
      by_cases before : S ≤ 10048
      · have bottom := r.contains_time before (by omega)
        rw [a] at bottom
        simp only [Panel.Inside] at top bottom ⊢
        omega
      have bottom := r.contains_time (i := 10136) (by omega) (by omega)
      rw [d] at bottom
      simp only [Panel.Inside] at top bottom ⊢
      omega
    omega
  simpa [clock,one] using lo

/-- Two departures force an unread mark into the box. This occurs
earlier at every multiple beyond the least lag. -/
theorem obstruction (hm : 0 < m) (hi : S < 10181) (reach : 10256 < S+104*m) :
    ¬ Good (rule k hk) S (104*m) (scale drift m) := by
  rintro ⟨W,r⟩
  have lo := no_earlier hk hm r
  have c := (common hk hm lo (z := (16,-2)) (by decide)).mpr (.inl (by decide))
  apply excludes r c
  have x := r.contains_time (i := 10180) (by omega) (by omega)
  have y := r.contains_time (i := 10256) (by omega) reach
  obtain ⟨_,_,_,a,b⟩ := edges hk
  rw [a] at x
  rw [b] at y
  simp only [Panel.Inside] at x y ⊢
  omega

theorem rectangles (hm : 0 < m) :
    Good (rule k hk) S (104*m) (scale drift m) ↔
      (m=1 ∧ 10077 ≤ S ∧ S < 10153) ∨ 10181 ≤ S := by
  constructor
  · rintro ⟨W,r⟩
    have lo := no_earlier hk hm r
    by_cases hi : S < 10181
    · have miss : ¬ 10256 < S+104*m := fun h => obstruction hk hm hi h ⟨W,r⟩
      omega
    omega
  · rintro (⟨rfl,lo,hi⟩|lo)
    · exact early hk lo hi
    exact late hk lo hm

theorem spectrum {q : Nat} {v : Cell} :
    Good (rule k hk) S q v ↔ Allowed 104 drift q v ∧
      ((q=104 ∧ 10077 ≤ S ∧ S < 10153) ∨ 10181 ≤ S) := by
  constructor
  · rintro ⟨W,r⟩
    have a := ((observations hk r.positive).mp r.readings).2
    refine ⟨a,?_⟩
    obtain ⟨m,hm,rfl,rfl⟩ := a
    have := (rectangles hk hm (S := S)).mp ⟨W,r⟩
    omega
  · rintro ⟨⟨m,hm,rfl,rfl⟩,h⟩
    exact (rectangles hk hm).mpr (by omega)

theorem any_rectangle :
    (∃ q v, Good (rule k hk) S q v) ↔ (10077 ≤ S ∧ S < 10153) ∨ 10181 ≤ S := by
  constructor
  · rintro ⟨q,v,h⟩
    have := ((spectrum hk).mp h).2
    omega
  · intro h
    exact ⟨_,_,(rectangles hk (by decide : 0<1)).mpr (by omega)⟩

theorem permanent_start :
    (∀ T, S ≤ T → ∀ m, 0 < m → Good (rule k hk) T (104*m) (scale drift m)) ↔
      10181 ≤ S := by
  constructor
  · intro all
    have := (rectangles hk (by decide : 0<2)).mp (all S (Nat.le_refl _) 2 (by decide))
    omega
  · exact fun lo _ hi _ hm => late hk (Nat.le_trans lo hi) hm

end AtlasFrontier.LRPowers
