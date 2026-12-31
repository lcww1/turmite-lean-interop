import Bridge172.Field

/-! A conditional exact clearance cut for LLRRRLLLLLLRRLRL.

The only hypothesis is the whole-state equality at clock 100,384,768.
None of the following conclusions discharges that prefix obligation.
`Clear` is the separation condition for the visit theorem at the Atlas
entrance, as distinct from an onset of translation or a rectangle test. -/

namespace AtlasFrontier.Bridge172
open TurmiteInterop TurmiteInterop.SparseReplay TurmiteInterop.Itinerary
open TurmiteLean.Highways.Frontier.LLRRRLLLLLLRRLRL (band a0)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 32000000
set_option Elab.async false
attribute [local irreducible] walk

abbrev X := pos (ant band) blank

theorem path_from_hit {T : Nat}
    (hit : band.Entry a0 (TurmiteLean.Highways.orbit band.word T)) :
    path = (List.range 172).map fun i => X (T+i) := by
  have same := TurmiteLean.Highways.Frontier.run_orbit band.word 0 T
  rw [Nat.zero_add] at same
  rw [← same] at hit
  exact actual_block (s := TurmiteLean.Highways.blank) (T := T)
    hit AtlasFrontier.LLRRRLLLLLLRRLRL.evidence.checked

attribute [local irreducible] TurmiteLean.Highways.orbit
variable (pre : Prior)
include pre

theorem block_eq : path = (List.range 172).map fun i => X (100393112+i) :=
  path_from_hit (T := 100393112) (entered pre)

theorem moved_eq (i : Nat) : X (100393112+i) = moved i := by
  have tr : Translates (ant band) blank 100393112 172 (2,-2) := (classified pre).translates
  have base : path[i%172]?.getD (0,0) = X (100393112+i%172) := by
    simp [block_eq pre,Nat.mod_lt i (by decide : 0 < 172)]
  have h := iterate tr (i/172) (100393112+i%172) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  rw [moved,base]
  exact h

/-- The corner would be too large if it included its northwest vertex. -/
theorem twice : X 100393237 = (251,-256) ∧ X 100393709 = (251,-256) :=
  ⟨(moved_eq pre 125).trans repeat_cell.1,(moved_eq pre 597).trans repeat_cell.2⟩

theorem later_block (i : Nat) (hi : i < 172) : safe (X (100393710+i)) := by
  have hz := of_decide_eq_true (List.all_eq_true.mp inside _ (List.mem_range.mpr hi))
  rw [show 100393710+i = 100393112+(598+i) by omega,moved_eq pre]
  exact hz

theorem clear_iff {h : Plan (ant band) blank}
    (n : h.N = 100393112) (p : h.p = 172) (K : Nat) :
    h.Clear K ↔ 100393710 ≤ K := by
  have tr : Translates (ant band) blank 100393112 172 (2,-2) := (classified pre).translates
  have reached : walk (ant band) blank 100393285 = decode grid sampled :=
    atCut pre 325 (by decide)
  have off : ¬safe (X 100393285) := by
    unfold X pos
    rw [reached]
    change ¬safe sampled.cell
    rw [exception.1]
    decide
  have zero : ∀ z, safe z → ink (ant band) blank 100393285 z = 0 := by
    intro z hz
    unfold ink
    rw [reached]
    exact blank_field hz
  obtain ⟨early,late⟩ := twice pre
  rw [Plan.Clear,n,p]
  exact first_clear_of_corner (L := 100393709) tr (by decide) (by decide) southeast
    mixed (by decide) off zero ⟨100393237,by decide,early.trans late.symm⟩
    (later_block pre) stable K

/-- The visit theorem holds for every cut at or beyond the exact threshold. -/
theorem sharp :
    ∃ h : Plan (ant band) blank, h.N = 100393112 ∧ h.p = 172 ∧ h.v = (2,-2) ∧
    (∀ K, h.Clear K ↔ 100393710 ≤ K) ∧
    ∀ K, 100393710 ≤ K → h.MinimumVisits K 1 := by
  obtain ⟨h,n,p,v,all⟩ := (classified pre).visits
  have cut := clear_iff pre n p
  exact ⟨h,n,p,v,cut,fun K k => all K ((cut K).mpr k)⟩

end AtlasFrontier.Bridge172
