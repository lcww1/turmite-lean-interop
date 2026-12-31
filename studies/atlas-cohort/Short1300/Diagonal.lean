import Short1300.Transfer
import Short700.Columns
import Short1300.DiagonalPattern
import Short1300.LLLLLRRRRRRRLL

/-! A 129-digit alphabet on the LLLLLRRRRRRRLL trajectory. The table
and its phase choices are predictions until identified with the drift
keys of the checked path. Only initial symbols on visited sites count. -/
namespace AtlasFrontier.Short1300.Diagonal
open TurmiteInterop TurmiteInterop.Itinerary
open Short700 Short700.Packets Short508.Sections LLLLLRRRRRRRLL
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev w := word
abbrev X := pos w blank

def plan : Plan w blank :=
  ⟨1174838,28224,(-60,60),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 28224).map fun i => X (1174838+i) := by
  have h : LastFailure.Path band.word 1174838 28224 path :=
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

private theorem first {t : Nat} (lo : 1174838 ≤ t) (hi : t < 1174838+28224) :
    -108 ≤ (X t).1 ∧ (X t).1 ≤ -21 := by
  have link := TurmiteLean.Highways.Frontier.run_orbit band.word 0 t
  rw [Nat.zero_add] at link
  have eq : X t = (TurmiteLean.Highways.orbit band.word t).cell :=
    (physical band.word TurmiteLean.Highways.blank t).trans
      (congrArg TurmiteLean.Highways.State.cell link)
  have h := evidence.2.cover (t-1174838) (by change t-1174838 < 28224;omega)
  change (Short62.panelAt broad LLLLLRRRRRRRLL.plan 0).Inside
    (TurmiteLean.Highways.orbit band.word (1174838+(t-1174838))).cell at h
  rw [Nat.add_sub_of_le lo] at h
  rw [eq]
  exact ⟨h.1,Int.le_of_lt_add_one h.2.1⟩

private theorem translated_bounds {N p : Nat} (hp : 0 < p)
    (tr : Translates w blank N p (-60,60))
    (localBounds : ∀ i, N ≤ i → i < N+p → -108 ≤ (X i).1 ∧ (X i).1 ≤ -21)
    {t : Nat} (ht : N ≤ t) :
    let k : Int := ↑((t-N)/p);
    -108-60*k ≤ (X t).1 ∧ (X t).1 ≤ -21-60*k := by
  let i := N+(t-N)%p
  have lo : N ≤ i := Nat.le_add_right _ _
  have a := localBounds i lo (Nat.add_lt_add_left (Nat.mod_lt _ hp) _)
  have split : i+p*((t-N)/p) = t := by
    unfold i
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le ht]
  have step : X t = shift (scale (-60,60) ((t-N)/p)) (X i) :=
    (congrArg X split.symm).trans (iterate tr ((t-N)/p) i lo)
  simp only [step,shift,scale]
  omega

private theorem tail {t : Nat} (ht : 1174838 ≤ t) :
    let k : Int := ↑((t-1174838)/28224);
    -108-60*k ≤ (X t).1 ∧ (X t).1 ≤ -21-60*k :=
  translated_bounds (by decide : 0 < 28224) plan.tr (fun _ => first) ht

/-- Section i has -300-60i ≤ x ≤ -241-60i. -/
theorem ready : Ready plan 5 3 := by
  constructor
  · refine ⟨(by decide : 1174838 < 1174838+28224*3),fun t late u hu e => ?_⟩
    have time : 1174838+28224*3 ≤ t := late
    have early : u ≤ 1174838+28224 := hu
    change X u = X t at e
    have a := tail (t:=t) (Nat.le_trans (by decide : 1174838 ≤ 1174838+28224*3) time)
    by_cases pre : u < 1174838
    · have b := seg1174838.bounded u pre
      rw [Replay.Frame.start] at b
      have lower : -108 ≤ (X u).1 := b.1
      rw [e] at lower
      omega
    have b := tail (t:=u) (Nat.le_of_not_lt pre)
    rw [e] at b
    omega
  · intro t lo hi
    have a := first (t:=t) lo hi
    change copyIndex (-60,60) (X t) + 3 ≤ 5
    simp only [copyIndex,show ¬ ((-60:Int) = 0) by decide,ite_false,Int.ediv_neg]
    omega

def keys := path.reverse.map (driftKey (-60,60))

theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

-- Bound the kernel reduction cache by checking 4 columns at a time.
private def matching := Columns.Same 60 (expand table) keys

private theorem strip0 : matching 0 4 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip1 : matching 4 8 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip2 : matching 8 12 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip3 : matching 12 16 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip4 : matching 16 20 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip5 : matching 20 24 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip6 : matching 24 28 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip7 : matching 28 32 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip8 : matching 32 36 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip9 : matching 36 40 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip10 : matching 40 44 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip11 : matching 44 48 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip12 : matching 48 52 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip13 : matching 52 56 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip14 : matching 56 60 :=
  Columns.check (depth:=15) (by decide +kernel)

/-- The certified slices partition the multiset. Neither sorting
nor partitioning needs any assumption about the positions in the input. -/
theorem census : Census plan table := by
  refine ⟨shape.2.1,shape.2.2,?_⟩
  rw [keys_eq]
  have join {a b c : Int} (l : matching a b) (r : matching b c)
      (lo : a ≤ b := by decide) (hi : b ≤ c := by decide) : matching a c :=
    Columns.split l r lo hi
  exact Columns.all (by decide : (0 : Int) < 60)
    (join (join (join strip0 (join strip1 strip2)) (join (join strip3 strip4) (join strip5 strip6))) (join (join (join strip7 strip8) (join strip9 strip10)) (join (join strip11 strip12) (join strip13 strip14))))

private theorem past (u : Nat) (h : u < plan.N) :
    copyIndex plan.v (X u) < (5 : Int) := by
  have b := seg1174838.bounded u h
  rw [Replay.Frame.start] at b
  have lower : -108 ≤ (X u).1 := b.1
  change copyIndex (-60,60) (X u) < (5 : Int)
  simp only [copyIndex,show ¬ ((-60:Int) = 0) by decide,ite_false,Int.ediv_neg]
  omega

theorem line_counts : ∀ i : Fin 20,
    let n := ([5,7,10,13,11,7,9,9,13,10,9,14,15,16,13,9,14,15,16,13] : List Nat)[i.val]'(by simp)
    (((i.val:Int),60-(i.val:Int)),n) ∈ table :=
  by decide +kernel

theorem law : Law := by
  intro z h
  apply Mask.lookup census ready (by decide) past threshold
  change (5 : Int) ≤ copyIndex (-60,60) z
  simp only [copyIndex,show ¬ ((-60:Int) = 0) by decide,ite_false,Int.ediv_neg]
  omega

theorem period (n : Nat) : Mask.Period word (-1,1) n ↔ 20 ∣ n :=
  period_of law n

theorem phase_period (n : Nat) : Mask.PalettePeriod word (-1,1) n ↔ 20 ∣ n := by
  constructor
  · exact fun h => (period n).mp h.forced
  rintro ⟨k,rfl⟩
  apply Mask.palette census ready past 241
  · intro z hz
    have h : z.1 ≤ -241 := hz
    change (5 : Int) ≤ copyIndex (-60,60) z
    simp only [copyIndex,show ¬ ((-60:Int) = 0) by decide,ite_false,Int.ediv_neg]
    omega
  · exact fun z j => invariant z j k

theorem visit_period (n : Nat) : Mask.VisitPeriod word (-1,1) n ↔ 20 ∣ n := by
  have down : Mask.Down plan.v (-1,1) := by change Mask.Down (-60,60) (-1,1); unfold Mask.Down; decide
  constructor
  · exact fun h => (phase_period n).mp (Mask.visits_palette plan down n h)
  rintro ⟨k,rfl⟩
  rw [Mask.visits_iff plan down]
  exact fun z => Mask.counts_equal census (fun j => invariant z j k)

theorem strip {x : Row} (h : x ∈ table) (i : Nat) :
    -300-60*(i : Int) ≤ (site plan 5 i x.1).1 ∧
      (site plan 5 i x.1).1 ≤ -241-60*(i : Int) := by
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
    ObsPeriod (machine w 13) (encode b 13) q ↔
      ∃ d, 0 < d ∧ q = 28224*d ∧
        ∃ Q, ∀ i, Q ≤ i → read plan table 5 b (i+d) = read plan table 5 b i :=
  census.spectrum ready (by decide) ok path q

/-- A single cut works simultaneously for every sequence of packets and
every candidate lag. No finite-support assumption on the colouring. -/
theorem code :
    ∀ f : Nat → Packet,
      (∀ i, f i ∈ Packets.alphabet w table) ↔
        ∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 5 b = f ∧
          ∀ q, ObsPeriod (machine w 13) (encode b 13) q ↔
            ∃ d, 0 < d ∧ q = 28224*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  refine fun f => ⟨fun ok => ?_,?_⟩
  · obtain ⟨b,v,h,e⟩ := (image f).mpr ok
    exact ⟨b,v,h,e,fun q => by rw [spectrum v h,e]⟩
  rintro ⟨b,v,h,e,_⟩
  exact (image f).mp ⟨b,v,h,e⟩

end AtlasFrontier.Short1300.Diagonal
