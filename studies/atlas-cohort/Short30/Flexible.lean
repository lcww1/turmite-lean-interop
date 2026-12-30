import Short30.Rows
import Short30.Half
import Short25.Flexible

/-! Two new pairs. Reuse the single-pair criterion, the long-period
profile checks and the earlier census of 151 flexible trajectories. -/
namespace AtlasFrontier.Short30
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] orbit

def sample := Short25.sample ++ more

theorem pilot_count :
    count first11 = ⟨11,620690,12980,227,235,8,3,6,3,1⟩ ∧
    (first11.map fun r => r.c.delay).sum = 2614 := by decide +kernel

theorem census :
    count more = ⟨30,2096447,43168,579,594,23,6,18,15,1⟩ ∧
    more.countP extra = 7 ∧ (more.map fun r => r.c.delay).sum = 13047 ∧
    (more.map wrap).sum = 13 ∧ (more.map pairedCount).sum = 2 ∧
    (more.all fun r => decide (r.c.delay ≤ 8418)) = true ∧
    (more.filter beyond).map (fun r => r.c.spelling) = ["LLRRLRLRRLLR"] :=
  by decide +kernel

theorem combined : uniqueWords sample ∧
    count sample = ⟨181,4026926,136260,3167,3249,118,36,95,101,14⟩ ∧
    (sample.countP fun r => r.contains) = 111 ∧
    sample.countP extra = 34 ∧ (sample.map fun r => r.c.delay).sum = 50025 ∧
    (sample.map wrap).sum = 70 ∧ (sample.map pairedCount).sum = 12 ∧
    (sample.countP fun r => 0 < pairedCount r) = 11 :=
  by decide +kernel

theorem longest (s : Nat) :
    (∃ q v, Good LLRRRLRRRLRLLLL.band.word s q v) ↔ 81290 ≤ s :=
  LLRRRLRRRLRLLLL.proved.any_rectangle s

open LLRRLRLRRLLR in
theorem at_four : Paired result 4 :=
  locate (xs := path) seg54889 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem restrict {g : Profile} {B : Panel} {p : Nat} {xs : List Cell}
    (ok : g.check B p xs = true) : g.check g.box p xs = true := by
  simp only [Profile.check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  exact ⟨⟨⟨⟨⟨a,fun z hz => ⟨(b z hz).1,(b z hz).1⟩⟩,c⟩,d⟩,e⟩,f⟩

open LLRRRLRRRLRLLLL in
theorem at_962 : Paired result 962 :=
  locate (xs := path) seg72872 (by decide +kernel) plan3[0] plan3[1]
    (restrict (B := broad) (List.all_eq_true.mp testplan3 plan3[0] (List.getElem_mem (by decide))))
    (restrict (B := broad) (List.all_eq_true.mp testplan3 plan3[1] (List.getElem_mem (by decide))))
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem exceptional : (more.filter fun r => r.c.boxes + wrap r != r.c.cap) =
    [LLRRLRLRRLLR.result,LLRRRLRRRLRLLLL.result] := by rfl

variable {r : Record} {f : Nat → Panel}

private theorem ordinary (eq : r.c.boxes + wrap r = r.c.cap) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r ∧
    ∀ j, j < r.c.lag → ¬ joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 := by
  have ok : candidate r = false := by
    by_cases c : r.contains = true
    · simp only [wrap,c,ite_true,Nat.add_zero] at eq
      simp [candidate,atCap,eq]
    · simp [candidate,c]
  have a := routine ok f h
  have b := h.balance
  have zero : doubles r.c.word r.c.obs r.c.lag f r.c.lag = 0 := by omega
  have small := Short25.grows (r:=r) (f:=f) (show r.c.lag-1 ≤ r.c.lag by omega)
  have clear : pairedCount r = 0 := by unfold pairedCount; omega
  rw [clear]
  exact ⟨a,zero,by omega,fun _ hj => Short25.no_pair (r:=r) zero hj⟩

private theorem different : LLRRLRLRRLLR.result ≠ LLRRRLRRRLRLLLL.result :=
  fun e => (by decide : ¬ 46 = 8544) (congrArg (fun t : Record => t.c.lag) e)

/-- Every paired slide in the 30 new trajectories, for any choice of
tight windows, including the final slide into the next period. -/
theorem counted (mem : r ∈ more) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r ∧
    doubles r.c.word r.c.obs r.c.lag f (r.c.lag-1) = pairedCount r ∧
    ∀ j, j < r.c.lag →
      (joint r.c.word r.c.lag (r.c.obs+j) (f j) (f (j+1)) = 1 ↔
       (r = LLRRLRLRRLLR.result ∧ j = 4) ∨ (r = LLRRRLRRRLRLLLL.result ∧ j = 962)) := by
  by_cases one : r = LLRRLRLRRLLR.result
  · subst r
    have facts : wrap LLRRLRLRRLLR.result = 0 ∧ pairedCount LLRRLRLRRLLR.result = 1 :=
      by decide +kernel
    rw [facts.1,facts.2]
    obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) at_four h
    exact ⟨a,b,c,fun j lt => by simpa [different] using d j lt⟩
  by_cases two : r = LLRRRLRRRLRLLLL.result
  · subst r
    have facts : wrap LLRRRLRRRLRLLLL.result = 0 ∧ pairedCount LLRRRLRRRLRLLLL.result = 1 :=
      by decide +kernel
    rw [facts.1,facts.2]
    obtain ⟨a,b,c,d⟩ := Short25.single (by decide +kernel) (by decide) at_962 h
    exact ⟨a,b,c,fun j lt => by simpa [one] using d j lt⟩
  have eq : r.c.boxes + wrap r = r.c.cap := by
    apply Classical.byContradiction
    intro bad
    have found : r ∈ more.filter (fun t => t.c.boxes + wrap t != t.c.cap) :=
      List.mem_filter.mpr ⟨mem,by simp [bad]⟩
    rw [exceptional] at found
    simp [one,two] at found
  obtain ⟨a,b,c,d⟩ := ordinary eq h
  exact ⟨a,b,c,fun j lt => by simp [one,two,d j lt]⟩

theorem decomposition (mem : r ∈ sample) (h : Windows r f) :
    changed (f (r.c.lag-1)) (f r.c.lag) = wrap r ∧
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = pairedCount r := by
  rcases List.mem_append.mp mem with old | added
  · exact Short25.decomposition old h
  obtain ⟨a,b,_⟩ := counted added h
  exact ⟨a,b⟩

end AtlasFrontier.Short30
