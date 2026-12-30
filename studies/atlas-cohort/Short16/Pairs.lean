import Short16.Rows
import Short16.Two

/-! Exact positions of all simultaneous edge changes in the new group.
The period identifies each of the sixteen records within this group. -/
namespace AtlasFrontier.Short16
open TurmiteLean.Highways.Frontier Short62 Short38 LastFailure LastFailure.Edges
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def ordinary := block1 ++ block2 ++ (block3 ++ block4 ++ block5)

theorem split (r : Entry) : r ∈ more ↔
    r = LLRRRLRLRRLLLR.result ∨ r ∈ ordinary.map liftRecord := by
  simp only [more,first7,later,ordinary,List.map_append,List.mem_append,List.mem_singleton]
  grind

open LLRRRLLRLLLRL in
theorem at4 : Paired result 4 :=
  locate (xs := path) seg101427 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRLLRRRLLLLRL in
theorem at12 : Paired result 12 :=
  locate (xs := path) seg103671 (by decide +kernel) plan[0] plan[1]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRLLRRRLLLLRL in
theorem at224 : Paired result 224 :=
  locate (xs := path) seg103671 (by decide +kernel) plan[7] plan[8]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

open LLRRLRLRRLLL in
theorem at33 : Paired result 33 :=
  locate (xs := path) seg122448 (by decide +kernel) plan[2] plan[3]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

def offsets (p : Nat) : List Nat :=
  if p = 358 then [4] else if p = 334 then [12,224] else if p = 46 then [33] else []

theorem paired_words : (more.map (fun r => r.c.lag)).Nodup ∧
    ((more.filter fun r => !(offsets r.c.lag).isEmpty).map fun r => (r.c.spelling,r.c.lag)) =
    [("LLRRRLLRLLLRL",358),("LLRRLLRRRLLLLRL",334),("LLRRLRLRRLLL",46)] :=
  by decide +kernel

def candidatePair (u : Record) :=
  u.c.boxes + wrap u != u.c.cap || !(offsets u.c.lag).isEmpty

theorem exceptions : ordinary.filter candidatePair =
    [LLRRRLLRLLLRL.result,LLRRLLRRRLLLLRL.result,LLRRLRLRRLLL.result] := by rfl

variable {r : Entry} {f : Nat → Panel}

def Locations (s : Entry) (g : Nat → Panel) :=
    changed (g (s.c.lag-1)) (g s.c.lag) = s.wrap ∧
    doubles s.c.word s.c.obs s.c.lag g s.c.lag = s.pairedCount ∧
    doubles s.c.word s.c.obs s.c.lag g (s.c.lag-1) = s.pairedCount ∧
    ∀ j, j < s.c.lag →
      (joint s.c.word s.c.lag (s.c.obs+j) (g j) (g (j+1)) = 1 ↔ j ∈ offsets s.c.lag)

private theorem none {s : Entry} (h : s.Windows f)
    (eq : s.c.boxes + s.wrap = s.c.cap) (no : offsets s.c.lag = [])
    (a : changed (f (s.c.lag-1)) (f s.c.lag) = s.wrap) : Locations s f := by
  have b := s.accounting h
  have zero : doubles s.c.word s.c.obs s.c.lag f s.c.lag = 0 := by omega
  have grows (i j : Nat) (le : i ≤ j) : doubles s.c.word s.c.obs s.c.lag f i ≤
      doubles s.c.word s.c.obs s.c.lag f j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [doubles]; omega
  have small := grows (s.c.lag-1) s.c.lag (by omega)
  have clear : s.pairedCount = 0 := by unfold Entry.pairedCount; omega
  unfold Locations
  rw [clear]
  refine ⟨a,zero,by omega,?_⟩
  intro j hj
  have k := grows (j+1) s.c.lag hj
  rw [doubles] at k
  rw [no]
  simp only [List.not_mem_nil,iff_false]
  omega

private theorem regular {u : Record} (mem : u ∈ ordinary) (h : Windows u f) :
    Locations (liftRecord u) f := by
  cases c : candidatePair u with
  | false =>
    have both : u.c.boxes + wrap u = u.c.cap ∧ offsets u.c.lag = [] := by
      simpa [candidatePair] using c
    have ok : candidate u = false := by
      have eq := both.1
      by_cases inside : u.contains = true
      · simp only [wrap,inside,ite_true,Nat.add_zero] at eq
        simp [candidate,atCap,eq]
      · simp [candidate,inside]
    exact none (s:=liftRecord u) h both.1 both.2 (routine ok f h)
  | true =>
    have found := List.mem_filter.mpr ⟨mem,c⟩
    rw [exceptions] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl
    · obtain ⟨a,b,c',d⟩ := Short25.single (by decide +kernel) (by decide) at4 h
      refine ⟨a,b,c',fun j lt => ?_⟩
      exact (d j lt).trans List.mem_singleton.symm
    · obtain ⟨a,b,c',d⟩ := two (by decide +kernel) (by decide) (by decide) at12 at224 h
      refine ⟨a,b,c',fun j lt => ?_⟩
      exact (d j lt).trans (show (j = 12 ∨ j = 224) ↔ j ∈ [12,224] by simp)
    · obtain ⟨a,b,c',d⟩ := Short25.single (by decide +kernel) (by decide) at33 h
      refine ⟨a,b,c',fun j lt => ?_⟩
      exact (d j lt).trans List.mem_singleton.symm

theorem counted (mem : r ∈ more) (h : r.Windows f) : Locations r f := by
  rcases (split r).mp mem with gap | usual
  · have eq : r.c.boxes = r.c.cap ∧ r.wrap = 0 ∧ offsets r.c.lag = [] := by
      rw [gap]
      decide +kernel
    have := r.accounting h
    exact none h (by omega) eq.2.2 (by omega)
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp usual
  exact regular m h

end AtlasFrontier.Short16
