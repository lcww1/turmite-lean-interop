import Short700.Columns
import ShortMillion.Count
import ShortMillion.LLLLLLRRLRRRRRLL

/-! A 112-digit alphabet on the LLLLLLRRLRRRRRLL trajectory. The table
and its phase choices are predictions until identified with the drift
keys of the checked path. Only initial symbols on visited sites count. -/
namespace AtlasFrontier.ShortMillion.Profile
open TurmiteInterop TurmiteInterop.Itinerary
open Short700 Short700.Packets Short508.Sections LLLLLLRRLRRRRRLL
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev w := word
abbrev X := pos w blank

def plan : Plan w blank :=
  ⟨712770,18996,(42,-42),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 18996).map fun i => X (712770+i) := by
  have h : LastFailure.Path band.word 712770 18996 path :=
    traced
  have link (i : Nat) :
      TurmiteLean.Highways.Frontier.runFrom band.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit band.word i := by
    have e := TurmiteLean.Highways.Frontier.run_orbit band.word 0 i
    rw [Nat.zero_add] at e
    exact e
  apply List.ext_getElem
  · simp only [h.1,List.length_map,List.length_range]
  intro i hi _
  rw [List.getElem_map,List.getElem_range,h.2]
  exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
    (physical band.word TurmiteLean.Highways.blank _).symm

private theorem first {t : Nat} (lo : 712770 ≤ t) (hi : t < 712770+18996) :
    45 ≤ (X t).1 ∧ (X t).1 ≤ 103 := by
  have link := TurmiteLean.Highways.Frontier.run_orbit band.word 0 t
  rw [Nat.zero_add] at link
  have eq : X t = (TurmiteLean.Highways.orbit band.word t).cell :=
    (physical band.word TurmiteLean.Highways.blank t).trans
      (congrArg TurmiteLean.Highways.State.cell link)
  have h := evidence.2.cover (t-712770) (by change t-712770 < 18996;omega)
  change (Short62.panelAt broad LLLLLLRRLRRRRRLL.plan 0).Inside
    (TurmiteLean.Highways.orbit band.word (712770+(t-712770))).cell at h
  rw [Nat.add_sub_of_le lo] at h
  rw [eq]
  exact ⟨h.1,Int.le_of_lt_add_one h.2.1⟩

private theorem translated_bounds {N p : Nat} (hp : 0 < p)
    (tr : Translates w blank N p (42,-42))
    (localBounds : ∀ i, N ≤ i → i < N+p → 45 ≤ (X i).1 ∧ (X i).1 ≤ 103)
    {t : Nat} (ht : N ≤ t) :
    let k : Int := ↑((t-N)/p);
    45+42*k ≤ (X t).1 ∧ (X t).1 ≤ 103+42*k := by
  let i := N+(t-N)%p
  have lo : N ≤ i := Nat.le_add_right _ _
  have a := localBounds i lo (Nat.add_lt_add_left (Nat.mod_lt _ hp) _)
  have split : i+p*((t-N)/p) = t := by
    unfold i
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le ht]
  have step : X t = shift (scale (42,-42) ((t-N)/p)) (X i) :=
    (congrArg X split.symm).trans (iterate tr ((t-N)/p) i lo)
  simp only [step,shift,scale]
  omega

private theorem tail {t : Nat} (ht : 712770 ≤ t) :
    let k : Int := ↑((t-712770)/18996);
    45+42*k ≤ (X t).1 ∧ (X t).1 ≤ 103+42*k :=
  translated_bounds (by decide : 0 < 18996) plan.tr (fun _ => first) ht

/-- Section i has 210+42i ≤ x ≤ 251+42i. -/
theorem ready : Ready plan 5 3 := by
  constructor
  · refine ⟨(by decide : 712770 < 712770+18996*3),fun t late u hu e => ?_⟩
    have time : 712770+18996*3 ≤ t := late
    have early : u ≤ 712770+18996 := hu
    change X u = X t at e
    have a := tail (t:=t) (Nat.le_trans (by decide : 712770 ≤ 712770+18996*3) time)
    by_cases pre : u < 712770
    · have b := seg712770.bounded u pre
      rw [Replay.Frame.start] at b
      have upper : (X u).1 < 104 := b.2.1
      rw [e] at upper
      omega
    have b := tail (t:=u) (Nat.le_of_not_lt pre)
    rw [e] at b
    omega
  · intro t lo hi
    have a := first (t:=t) lo hi
    change copyIndex (42,-42) (X t) + 3 ≤ 5
    simp only [copyIndex,show ¬ ((42:Int) = 0) by decide,ite_false]
    omega

def keys := path.reverse.map (driftKey (42,-42))

theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

-- Bound the kernel reduction cache by checking three columns at a time.
private def matching := Columns.Same 42 (expand table) keys

private theorem strip0 : matching 0 3 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip1 : matching 3 6 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip2 : matching 6 9 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip3 : matching 9 12 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip4 : matching 12 15 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip5 : matching 15 18 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip6 : matching 18 21 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip7 : matching 21 24 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip8 : matching 24 27 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip9 : matching 27 30 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip10 : matching 30 33 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip11 : matching 33 36 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip12 : matching 36 39 :=
  Columns.check (depth:=13) (by decide +kernel)

private theorem strip13 : matching 39 42 :=
  Columns.check (depth:=13) (by decide +kernel)

/-- The fourteen certified slices partition the multiset. Neither sorting
nor partitioning needs any assumption about the positions in the input. -/
theorem census : Census plan table := by
  refine ⟨shape.2.1,shape.2.2,?_⟩
  rw [keys_eq]
  have join {a b c : Int} (l : matching a b) (r : matching b c)
      (lo : a ≤ b := by decide) (hi : b ≤ c := by decide) : matching a c :=
    Columns.split l r lo hi
  exact Columns.all (by decide : (0 : Int) < 42)
    (join (join (join strip0 (join strip1 strip2)) (join (join strip3 strip4) (join strip5 strip6))) (join (join strip7 (join strip8 strip9)) (join (join strip10 strip11) (join strip12 strip13))))

theorem strip {x : Row} (h : x ∈ table) (i : Nat) :
    210+42*(i : Int) ≤ (site plan 5 i x.1).1 ∧
      (site plan 5 i x.1).1 ≤ 251+42*(i : Int) := by
  have col := representative h
  simp only [site,plan,shift,scale]
  omega

/-- All departure ranks at this actual site, starting with zero. -/
theorem visits {x : Row} (h : x ∈ table) (i j : Nat) :
    (∃ t, X t = site plan 5 i x.1 ∧ rank X (site plan 5 i x.1) t = j) ↔ j < x.2 := by
  rw [← census.count h]
  exact ready.frequency (census.present h) i j

/-- The tabulated phases are both necessary and sufficient. -/
theorem permitted {x : Row} (h : x ∈ table) (i a : Nat) :
    Fits w blank (site plan 5 i x.1) a ↔ a ∈ phases x.2 := by
  rw [← ready.phases (census.present h),census.count h,← choices x h]
  rfl

/-- Every sequence of admissible packets occurs on the visited cells of
the path, and every such trajectory yields admissible packets. -/
theorem image (f : Nat → Packet) :
    (∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 5 b = f) ↔
      ∀ i, f i ∈ Packets.alphabet w table := census.image ready f

theorem spectrum {b : State}
    (ok : Valid w b) (path : Follows w blank b) (q : Nat) :
    ObsPeriod (machine w 15) (encode b 15) q ↔
      ∃ d, 0 < d ∧ q = 18996*d ∧
        ∃ Q, ∀ i, Q ≤ i → read plan table 5 b (i+d) = read plan table 5 b i :=
  census.spectrum ready (by decide) ok path q

/-- A single cut works simultaneously for every sequence of packets and
every candidate lag. No finite-support assumption on the colouring. -/
theorem code :
    ∀ f : Nat → Packet,
      (∀ i, f i ∈ Packets.alphabet w table) ↔
        ∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 5 b = f ∧
          ∀ q, ObsPeriod (machine w 15) (encode b 15) q ↔
            ∃ d, 0 < d ∧ q = 18996*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  refine fun f => ⟨fun ok => ?_,?_⟩
  · obtain ⟨b,v,h,e⟩ := (image f).mpr ok
    exact ⟨b,v,h,e,fun q => by rw [spectrum v h,e]⟩
  rintro ⟨b,v,h,e,_⟩
  exact (image f).mp ⟨b,v,h,e⟩

end AtlasFrontier.ShortMillion.Profile
