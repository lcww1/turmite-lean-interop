import Short1300.Transfer
import Short700.Columns
import Short1300.ObliquePattern
import Short1300.LRLRLRLRRRRRRRLR

/-! A 1163-digit alphabet on the LRLRLRLRRRRRRRLR trajectory. The table
and its phase choices are predictions until identified with the drift
keys of the checked path. Only initial symbols on visited sites count. -/
namespace AtlasFrontier.Short1300.Oblique
open TurmiteInterop TurmiteInterop.Itinerary
open Short700 Short700.Packets Short508.Sections LRLRLRLRRRRRRRLR
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev w := word
abbrev X := pos w blank

def plan : Plan w blank :=
  ⟨1099006,27528,(24,78),valid_blank _,by decide,by decide,
    proved.classified.translates,proved.classified.least.2⟩

private theorem walk :
    path = (List.range 27528).map fun i => X (1099006+i) := by
  have h : LastFailure.Path band.word 1099006 27528 path :=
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

private theorem first {t : Nat} (lo : 1099006 ≤ t) (hi : t < 1099006+27528) :
    53 ≤ (X t).1 ∧ (X t).1 ≤ 121 := by
  have link := TurmiteLean.Highways.Frontier.run_orbit band.word 0 t
  rw [Nat.zero_add] at link
  have eq : X t = (TurmiteLean.Highways.orbit band.word t).cell :=
    (physical band.word TurmiteLean.Highways.blank t).trans
      (congrArg TurmiteLean.Highways.State.cell link)
  have h := evidence.2.cover (t-1099006) (by change t-1099006 < 27528;omega)
  change (Short62.panelAt broad LRLRLRLRRRRRRRLR.plan 0).Inside
    (TurmiteLean.Highways.orbit band.word (1099006+(t-1099006))).cell at h
  rw [Nat.add_sub_of_le lo] at h
  rw [eq]
  exact ⟨h.1,Int.le_of_lt_add_one h.2.1⟩

private theorem translated_bounds {N p : Nat} (hp : 0 < p)
    (tr : Translates w blank N p (24,78))
    (localBounds : ∀ i, N ≤ i → i < N+p → 53 ≤ (X i).1 ∧ (X i).1 ≤ 121)
    {t : Nat} (ht : N ≤ t) :
    let k : Int := ↑((t-N)/p);
    53+24*k ≤ (X t).1 ∧ (X t).1 ≤ 121+24*k := by
  let i := N+(t-N)%p
  have lo : N ≤ i := Nat.le_add_right _ _
  have a := localBounds i lo (Nat.add_lt_add_left (Nat.mod_lt _ hp) _)
  have split : i+p*((t-N)/p) = t := by
    unfold i
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le ht]
  have step : X t = shift (scale (24,78) ((t-N)/p)) (X i) :=
    (congrArg X split.symm).trans (iterate tr ((t-N)/p) i lo)
  simp only [step,shift,scale]
  omega

private theorem tail {t : Nat} (ht : 1099006 ≤ t) :
    let k : Int := ↑((t-1099006)/27528);
    53+24*k ≤ (X t).1 ∧ (X t).1 ≤ 121+24*k :=
  translated_bounds (by decide : 0 < 27528) plan.tr (fun _ => first) ht

/-- Section i has 216+24i ≤ x ≤ 239+24i. -/
theorem ready : Ready plan 9 4 := by
  constructor
  · refine ⟨(by decide : 1099006 < 1099006+27528*4),fun t late u hu e => ?_⟩
    have time : 1099006+27528*4 ≤ t := late
    have early : u ≤ 1099006+27528 := hu
    change X u = X t at e
    have a := tail (t:=t) (Nat.le_trans (by decide : 1099006 ≤ 1099006+27528*4) time)
    by_cases pre : u < 1099006
    · have b := seg1099006.bounded u pre
      rw [Replay.Frame.start] at b
      have upper : (X u).1 < 139 := b.2.1
      rw [e] at upper
      omega
    have b := tail (t:=u) (Nat.le_of_not_lt pre)
    rw [e] at b
    omega
  · intro t lo hi
    have a := first (t:=t) lo hi
    change copyIndex (24,78) (X t) + 4 ≤ 9
    simp only [copyIndex,show ¬ ((24:Int) = 0) by decide,ite_false]
    omega

def keys := path.reverse.map (driftKey (24,78))

theorem keys_eq : plan.keys = keys := by
  unfold keys
  rw [walk]
  rfl

-- Bound the kernel reduction cache by checking 2 columns at a time.
private def matching := Columns.Same 24 (expand table) keys

private theorem strip0 : matching 0 2 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip1 : matching 2 4 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip2 : matching 4 6 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip3 : matching 6 8 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip4 : matching 8 10 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip5 : matching 10 12 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip6 : matching 12 14 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip7 : matching 14 16 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip8 : matching 16 18 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip9 : matching 18 20 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip10 : matching 20 22 :=
  Columns.check (depth:=15) (by decide +kernel)

private theorem strip11 : matching 22 24 :=
  Columns.check (depth:=15) (by decide +kernel)

/-- The certified slices partition the multiset. Neither sorting
nor partitioning needs any assumption about the positions in the input. -/
theorem census : Census plan table := by
  refine ⟨shape.2.1,shape.2.2,?_⟩
  rw [keys_eq]
  have join {a b c : Int} (l : matching a b) (r : matching b c)
      (lo : a ≤ b := by decide) (hi : b ≤ c := by decide) : matching a c :=
    Columns.split l r lo hi
  exact Columns.all (by decide : (0 : Int) < 24)
    (join (join (join strip0 (join strip1 strip2)) (join strip3 (join strip4 strip5))) (join (join strip6 (join strip7 strip8)) (join strip9 (join strip10 strip11))))

private theorem past (u : Nat) (h : u < plan.N) :
    copyIndex plan.v (X u) < (9 : Int) := by
  have b := seg1099006.bounded u h
  rw [Replay.Frame.start] at b
  have upper : (X u).1 < 139 := b.2.1
  change copyIndex (24,78) (X u) < (9 : Int)
  simp only [copyIndex,show ¬ ((24:Int) = 0) by decide,ite_false]
  omega

theorem line_counts : ∀ i : Fin 6,
    let n := ([1,6,7,8,9,4] : List Nat)[i.val]'(by simp)
    ((1+4*(i.val:Int),-38+13*(i.val:Int)),n) ∈ table :=
  by decide +kernel

theorem law : Law := by
  intro z h
  apply Mask.lookup census ready (by decide) past threshold
  change (9 : Int) ≤ copyIndex (24,78) z
  simp only [copyIndex,show ¬ ((24:Int) = 0) by decide,ite_false]
  omega

theorem period (n : Nat) : Mask.Period word (4,13) n ↔ 6 ∣ n :=
  period_of law n

theorem phase_period (n : Nat) : Mask.PalettePeriod word (4,13) n ↔ 6 ∣ n := by
  constructor
  · exact fun h => (period n).mp h.forced
  rintro ⟨k,rfl⟩
  apply Mask.palette census ready past 216
  · intro z hz
    have h : 216 ≤ z.1 := hz
    change (9 : Int) ≤ copyIndex (24,78) z
    simp only [copyIndex,show ¬ ((24:Int) = 0) by decide,ite_false]
    omega
  · intro z j
    change (driftKey (24,78) z,j) ∈ table ↔ (driftKey (24,78) (Mask.move (4,13) (6*k) z),j) ∈ table
    have eq : Mask.move (4,13) (6*k) z = shift (scale (24,78) k) z := by
      simp only [Mask.move,shift,scale,Prod.mk.injEq]
      constructor <;> omega
    rw [eq,driftKey_shift (by decide : ((24,78):Cell) ≠ (0,0))]

theorem visit_period (n : Nat) : Mask.VisitPeriod word (4,13) n ↔ 6 ∣ n := by
  have down : Mask.Down plan.v (4,13) := by change Mask.Down (24,78) (4,13); unfold Mask.Down; decide
  constructor
  · exact fun h => (phase_period n).mp (Mask.visits_palette plan down n h)
  exact Mask.whole plan down (m:=6) rfl

theorem strip {x : Row} (h : x ∈ table) (i : Nat) :
    216+24*(i : Int) ≤ (site plan 9 i x.1).1 ∧
      (site plan 9 i x.1).1 ≤ 239+24*(i : Int) := by
  have col := representative h
  simp only [site,plan,shift,scale]
  omega

/-- All departure ranks at this actual site, starting with zero. -/
theorem visits {x : Row} (h : x ∈ table) (i j : Nat) :
    (∃ t, X t = site plan 9 i x.1 ∧ rank X (site plan 9 i x.1) t = j) ↔ j < x.2 := by
  rw [← census.count h]
  exact ready.frequency (census.present h) i j

/-- The tabulated phases are both necessary and sufficient. -/
theorem permitted {x : Row} (h : x ∈ table) (i a : Nat) :
    Fits w blank (site plan 9 i x.1) a ↔ a ∈ phases x.2 := by
  rw [← ready.phases (census.present h),census.count h,← choices x h]
  rfl

/-- Every sequence of admissible packets occurs on the visited cells of
the path, and every such trajectory yields admissible packets. -/
theorem image (f : Nat → Packet) :
    (∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 9 b = f) ↔
      ∀ i, f i ∈ Packets.alphabet w table := census.image ready f

theorem spectrum {b : State}
    (ok : Valid w b) (path : Follows w blank b) (q : Nat) :
    ObsPeriod (machine w 15) (encode b 15) q ↔
      ∃ d, 0 < d ∧ q = 27528*d ∧
        ∃ Q, ∀ i, Q ≤ i → read plan table 9 b (i+d) = read plan table 9 b i :=
  census.spectrum ready (by decide) ok path q

/-- A single cut works simultaneously for every sequence of packets and
every candidate lag. No finite-support assumption on the colouring. -/
theorem code :
    ∀ f : Nat → Packet,
      (∀ i, f i ∈ Packets.alphabet w table) ↔
        ∃ b, Valid w b ∧ Follows w blank b ∧ read plan table 9 b = f ∧
          ∀ q, ObsPeriod (machine w 15) (encode b 15) q ↔
            ∃ d, 0 < d ∧ q = 27528*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  refine fun f => ⟨fun ok => ?_,?_⟩
  · obtain ⟨b,v,h,e⟩ := (image f).mpr ok
    exact ⟨b,v,h,e,fun q => by rw [spectrum v h,e]⟩
  rintro ⟨b,v,h,e,_⟩
  exact (image f).mp ⟨b,v,h,e⟩

end AtlasFrontier.Short1300.Oblique
