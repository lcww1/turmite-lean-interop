import Short700.Columns
import Short700.Count
import Short700.LRLRLRLRRRRRRLLR

/-! A 979-digit alphabet on the LRLRLRLRRRRRRLLR trajectory. The table
and its phase choices are predictions until identified with the drift
keys of the checked path. Only initial symbols on visited sites count. -/
namespace AtlasFrontier.Short700.Profile
open TurmiteInterop TurmiteInterop.Itinerary
open Packets Short508.Sections LRLRLRLRRRRRRLLR
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev w := word
abbrev X := pos w blank

def plan : Plan w blank :=
  ⟨645519,19680,(-24,-78),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 19680).map fun i => X (645519+i) := by
  have h : LastFailure.Path band.word 645519 19680 path :=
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

private theorem first {t : Nat} (lo : 645519 ≤ t) (hi : t < 645519+19680) :
    -86 ≤ (X t).1 ∧ (X t).1 ≤ -20 := by
  have link := TurmiteLean.Highways.Frontier.run_orbit band.word 0 t
  rw [Nat.zero_add] at link
  have eq : X t = (TurmiteLean.Highways.orbit band.word t).cell :=
    (physical band.word TurmiteLean.Highways.blank t).trans
      (congrArg TurmiteLean.Highways.State.cell link)
  have h := evidence.2.cover (t-645519) (by change t-645519 < 19680;omega)
  change (Short62.panelAt broad LRLRLRLRRRRRRLLR.plan 0).Inside
    (TurmiteLean.Highways.orbit band.word (645519+(t-645519))).cell at h
  rw [Nat.add_sub_of_le lo] at h
  rw [eq]
  exact ⟨h.1,Int.le_of_lt_add_one h.2.1⟩

private theorem translated_bounds {N p : Nat} (hp : 0 < p)
    (tr : Translates w blank N p (-24,-78))
    (localBounds : ∀ i, N ≤ i → i < N+p → -86 ≤ (X i).1 ∧ (X i).1 ≤ -20)
    {t : Nat} (ht : N ≤ t) :
    let k : Int := ↑((t-N)/p);
    -86-24*k ≤ (X t).1 ∧ (X t).1 ≤ -20-24*k := by
  let i := N+(t-N)%p
  have lo : N ≤ i := Nat.le_add_right _ _
  have a := localBounds i lo (Nat.add_lt_add_left (Nat.mod_lt _ hp) _)
  have split : i+p*((t-N)/p) = t := by
    unfold i
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le ht]
  have step : X t = shift (scale (-24,-78) ((t-N)/p)) (X i) :=
    (congrArg X split.symm).trans (iterate tr ((t-N)/p) i lo)
  simp only [step,shift,scale]
  omega

private theorem tail {t : Nat} (ht : 645519 ≤ t) :
    let k : Int := ↑((t-645519)/19680);
    -86-24*k ≤ (X t).1 ∧ (X t).1 ≤ -20-24*k :=
  translated_bounds (by decide : 0 < 19680) plan.tr (fun _ => first) ht

/-- Section i has -192-24i ≤ x ≤ -169-24i. -/
theorem ready : Ready plan 8 4 := by
  constructor
  · refine ⟨(by decide : 645519 < 645519+19680*4),fun t late u hu e => ?_⟩
    have time : 645519+19680*4 ≤ t := late
    have early : u ≤ 645519+19680 := hu
    change X u = X t at e
    have a := tail (t:=t) (Nat.le_trans (by decide : 645519 ≤ 645519+19680*4) time)
    by_cases pre : u < 645519
    · have b := seg645519.bounded u pre
      rw [Replay.Frame.start] at b
      have lower : -86 ≤ (X u).1 := b.1
      rw [e] at lower
      omega
    have b := tail (t:=u) (Nat.le_of_not_lt pre)
    rw [e] at b
    omega
  · intro t lo hi
    have a := first (t:=t) lo hi
    change copyIndex (-24,-78) (X t) + 4 ≤ 8
    simp only [copyIndex,show ¬ ((-24:Int) = 0) by decide,ite_false,Int.ediv_neg]
    omega

def keys := path.reverse.map (driftKey (-24,-78))

theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

-- Bound the kernel reduction cache by checking three columns at a time.
private def matching := Columns.Same 24 (expand table) keys

private theorem strip0 : matching 0 3 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip1 : matching 3 6 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip2 : matching 6 9 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip3 : matching 9 12 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip4 : matching 12 15 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip5 : matching 15 18 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip6 : matching 18 21 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip7 : matching 21 24 :=
  Columns.check (depth:=15) (by decide +kernel)

/-- The eight certified slices partition the multiset. Neither sorting
nor partitioning needs any assumption about the positions in the input. -/
theorem census : Census plan table := by
  refine ⟨shape.2.1,shape.2.2,?_⟩
  rw [keys_eq]
  have join {a b c : Int} (l : matching a b) (r : matching b c)
      (lo : a ≤ b := by decide) (hi : b ≤ c := by decide) : matching a c :=
    Columns.split l r lo hi
  exact Columns.all (by decide : (0 : Int) < 24)
    (join (join (join strip0 strip1) (join strip2 strip3))
      (join (join strip4 strip5) (join strip6 strip7)))

theorem strip {x : Row} (h : x ∈ table) (i : Nat) :
    -192-24*(i : Int) ≤ (site plan 8 i x.1).1 ∧
      (site plan 8 i x.1).1 ≤ -169-24*(i : Int) := by
  have col := representative h
  simp only [site,plan,shift,scale]
  omega

/-- All departure ranks at this actual site, starting with zero. -/
theorem visits {x : Row} (h : x ∈ table) (i j : Nat) :
    (∃ t, X t = site plan 8 i x.1 ∧ rank X (site plan 8 i x.1) t = j) ↔ j < x.2 := by
  rw [← census.count h]
  exact ready.frequency (census.present h) i j

/-- The tabulated phases are both necessary and sufficient. -/
theorem permitted {x : Row} (h : x ∈ table) (i a : Nat) :
    Fits w blank (site plan 8 i x.1) a ↔ a ∈ phases x.2 := by
  rw [← ready.phases (census.present h),census.count h,← choices x h]
  rfl

/-- Every sequence of admissible packets occurs on the visited cells of
the path, and every such trajectory yields admissible packets. -/
theorem image (f : Nat → Packet) :
    (∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 8 b = f) ↔
      ∀ i, f i ∈ Packets.alphabet w table := census.image ready f

theorem spectrum {b : State}
    (ok : Valid w b) (path : Follows w blank b) (q : Nat) :
    ObsPeriod (machine w 15) (encode b 15) q ↔
      ∃ d, 0 < d ∧ q = 19680*d ∧
        ∃ Q, ∀ i, Q ≤ i → read plan table 8 b (i+d) = read plan table 8 b i :=
  census.spectrum ready (by decide) ok path q

/-- A single cut works simultaneously for every sequence of packets and
every candidate lag. No finite-support assumption on the colouring. -/
theorem code :
    ∀ f : Nat → Packet,
      (∀ i, f i ∈ Packets.alphabet w table) ↔
        ∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 8 b = f ∧
          ∀ q, ObsPeriod (machine w 15) (encode b 15) q ↔
            ∃ d, 0 < d ∧ q = 19680*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  refine fun f => ⟨fun ok => ?_,?_⟩
  · obtain ⟨b,v,h,e⟩ := (image f).mpr ok
    exact ⟨b,v,h,e,fun q => by rw [spectrum v h,e]⟩
  rintro ⟨b,v,h,e,_⟩
  exact (image f).mp ⟨b,v,h,e⟩

end AtlasFrontier.Short700.Profile
