import Short508.Batch1
import Short38.Balance
import Short16.Entry

/-! At the longest position-to-observation wait in this sample, two
recessions of the north edge remove eight conflicts apiece. -/
namespace AtlasFrontier.Short508.LLRRLRRRLLLRRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure Rectangle
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
attribute [local irreducible] orbit

theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions band.word v q S) ↔ 353283 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses band.word v q S) ↔ 353284 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events band.word v q S) ↔ 354711 ≤ S) ∧
    ((∃ q v, Good band.word S q v) ↔ 354724 ≤ S) := by
  obtain ⟨p,b,_,e,_⟩ := (Short16.liftRecord result).clocks S
  exact ⟨p,b,e,proved.any_rectangle S⟩

/-- West, south and east edges stay fixed through the first pass. -/
theorem edge {i : Nat} {U : Panel} (hi : i ≤ 13)
    (h : Hull band.word (354711+i) 6112 U) :
    U = if i < 7 then ⟨-2,-114,22,53⟩ else
        if i < 13 then ⟨-2,-114,22,52⟩ else ⟨-2,-114,22,51⟩ := by
  have walk : Path band.word 354711 6112 path :=
    trace_sound seg354711 (by decide +kernel)
  have two := walk.twice proved.events
  split
  · apply Short38.same (by decide) h
    have good := Profile.sound (g:=plan0[0]) (B:=broad) two
      (List.all_eq_true.mp testplan0 _ (List.getElem_mem _))
    exact (good.2.2 i (Nat.zero_le _) (show i < 7 by omega)).1
  split
  · apply Short38.same (by decide) h
    have good := Profile.sound (g:=plan0[1]) (B:=broad) two
      (List.all_eq_true.mp testplan0 _ (List.getElem_mem _))
    exact (good.2.2 i (show 7 ≤ i by omega) (show i < 13 by omega)).1
  apply Short38.same (by decide) h
  have good := Profile.sound (g:=plan1[0]) (B:=broad) two
    (List.all_eq_true.mp testplan1 _ (List.getElem_mem _))
  exact (good.2.2 i (show 13 ≤ i by omega) (show i < 19 by omega)).1

theorem inventory :
    (sites.filter fun z => z.2 == -62).length = 8 ∧
    (sites.filter fun z => z.2 == -63).length = 8 ∧ sites.Nodup :=
  by decide +kernel

/-- Compare the boards at observation onset and one lag later on the
entire forward sweep. Only the conflicts in the lower row survive slide 7.
None survive slide 13. -/
theorem blockers {i : Nat} {U : Panel} (hi : i ≤ 13)
    (h : Hull band.word (354711+i) 6112 U) (z : Cell) :
    (Sweep U band.drift z ∧
      (orbit band.word 360823).symbols (shift band.drift 1 z) ≠
      (orbit band.word 354711).symbols z) ↔
    z ∈ sites ∧ (i < 7 ∨ i < 13 ∧ z.2 = -63) := by
  have eq := edge hi h
  have sub (x) (hx : U.Inside x) : broad.Inside x := by
    rw [eq] at hx
    split at hx <;> (try split at hx) <;> simp only [Panel.Inside,broad] at * <;> omega
  have sweep (hz : Sweep U band.drift z) : Sweep broad band.drift z := by
    obtain ⟨x,k,a,b⟩ := hz
    exact ⟨x,k,sub _ a,b⟩
  have bound (mem : z ∈ sites) : 4 ≤ z.1 ∧ z.1 ≤ 19 ∧ -63 ≤ z.2 ∧ z.2 ≤ -62 := by
    have check : (sites.all fun x =>
      decide (4 ≤ x.1 ∧ x.1 ≤ 19 ∧ -63 ≤ x.2 ∧ x.2 ≤ -62)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check _ mem)
  constructor
  · rintro ⟨hz,bad⟩
    have mem := (conflicts z (sweep hz)).mpr bad
    refine ⟨mem,?_⟩
    obtain ⟨x,k,a,b⟩ := hz
    have := bound mem
    have e := congrArg Prod.snd b
    simp only [band,shift] at e
    rw [eq] at a
    split at a <;> (try split at a) <;> simp only [Panel.Inside] at a <;> omega
  rintro ⟨mem,keep⟩
  have hz : Sweep U band.drift z := by
    refine ⟨z,0,?_,by simp⟩
    have := bound mem
    rw [eq]
    split <;> (try split) <;> simp only [Panel.Inside] <;> omega
  exact ⟨hz,(conflicts z (sweep hz)).mp mem⟩

end AtlasFrontier.Short508.LLRRLRRRLLLRRL
