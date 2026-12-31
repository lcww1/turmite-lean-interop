import Short350.Batch2
import Short38.Balance
import Short16.Entry

/-! A long wait for observations need not leave a one-step rectangle delay.
The period-110 path below has both a 114-move wait for observations and
eight further failures. Its first two departure hulls differ only at the
south edge. Both conflicts in its forward sweep leave there at once. -/
namespace AtlasFrontier.Short350.LLLLLRRLRRLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 267210 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 267211 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 267324 ≤ S) ∧
    ((∃ q v, Good band.word S q v) ↔ 267332 ≤ S) := by
  obtain ⟨p,b,_,e,_⟩ := (Short16.liftRecord result).clocks S
  exact ⟨p,b,e,proved.any_rectangle S⟩

/-- The first eight starts have the same hull. At the next start the south
edge rises and the east, west, and north boundaries are unchanged. -/
theorem edge {i : Nat} {U : Panel} (hi : i ≤ 8)
    (h : Hull band.word (267324+i) 110 U) :
    U = if i < 8 then ⟨-19,33,7,6⟩ else ⟨-19,34,7,5⟩ := by
  have walk : Path band.word 267324 110 path :=
    trace_sound seg267324 (by decide +kernel)
  have two := walk.twice proved.events
  split
  · apply Short38.same (by decide) h
    have good := Profile.sound (g:=plan[0]) (B:=broad) two (by decide +kernel)
    exact (good.2.2 i (Nat.zero_le _) (show i < 8 by omega)).1
  apply Short38.same (by decide) h
  have good := Profile.sound (g:=plan[1]) (B:=broad) two (by decide +kernel)
  exact (good.2.2 i (show 8 ≤ i by omega) (show i < 29 by omega)).1

/-- Fixed reference boards at the observation clock and one lag later.
The quantified sweep includes arbitrarily distant forward translates. -/
theorem blockers {i : Nat} {U : Panel} (hi : i ≤ 8)
    (h : Hull band.word (267324+i) 110 U) (z : Cell) :
    (Sweep U band.drift z ∧
      (orbit band.word 267434).symbols (shift band.drift 1 z) ≠
      (orbit band.word 267324).symbols z) ↔
    i < 8 ∧ (z = (-14,33) ∨ z = (-13,33)) := by
  have eq := edge hi h
  have sub (x) (hx : U.Inside x) : broad.Inside x := by
    rw [eq] at hx
    split at hx <;> simp only [Panel.Inside,broad] at * <;> omega
  have sweep (hz : Sweep U band.drift z) : Sweep broad band.drift z := by
    obtain ⟨x,k,a,b⟩ := hz
    exact ⟨x,k,sub _ a,b⟩
  constructor
  · rintro ⟨hz,bad⟩
    have mem := (conflicts z (sweep hz)).mpr bad
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
    refine ⟨?_,mem⟩
    obtain ⟨x,k,a,b⟩ := hz
    apply Classical.byContradiction
    intro late
    rw [eq,ite_eq_right late] at a
    rcases mem with m|m <;> rw [m] at b <;>
      simp only [Panel.Inside,band,shift,Prod.mk.injEq] at * <;> omega
  rintro ⟨lt,choice⟩
  have hz : Sweep U band.drift z := by
    refine ⟨z,0,?_,by simp⟩
    rw [eq,ite_eq_left lt]
    rcases choice with rfl|rfl <;> decide
  exact ⟨hz,(conflicts z (sweep hz)).mp (by simpa [sites] using choice)⟩

end AtlasFrontier.Short350.LLLLLRRLRRLR
