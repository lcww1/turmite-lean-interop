import Short62.Proof

/-! A negative phase test on a translated departure path forces every
valid board following the entire path to repeat observations at the
least position lag. The rectangle can begin later than the read law. -/
namespace AtlasFrontier.Short26
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
open LastFailure Short62
set_option autoImplicit false

theorem rigid_from_rays {b : Zone} {T p m : Nat} {xs : List Cell}
    (ev : Translation.Events b.word b.drift p T)
    (hp : 0 < p) (hd : b.drift ≠ (0,0)) (walk : Path b.word T p xs)
    (test : checkLeast xs b.drift p = true)
    (count : checkMinimum (xs.reverse.map (driftKey b.drift)) m = true)
    (rot : rotationTest (ant b) m = false) : Classified b blank T p m false := by
  have leg : b.Tail p (TurmiteLean.Highways.orbit b.word T) := by
    refine ⟨hp,hd,?_⟩
    intro k j _
    rw [run_orbit,run_orbit,Nat.add_comm (p*k),← Nat.add_assoc]
    exact repeat_observe ev _ (by omega) k
  have link (i : Nat) : runFrom b.word TurmiteLean.Highways.blank i =
      TurmiteLean.Highways.orbit b.word i := by
    have e := run_orbit b.word 0 i
    rw [Nat.zero_add] at e
    exact e
  rw [← link] at leg
  have tr : Translates (ant b) blank T p b.drift := AtlasFrontier.translation leg
  have eq : xs = (List.range p).map fun i => pos (ant b) blank (T+i) := by
    apply List.ext_getElem
    · simp [walk.1]
    intro i h _
    rw [List.getElem_map,List.getElem_range,walk.2]
    exact (congrArg TurmiteLean.Highways.State.cell (link _)).symm.trans
      (physical b.word TurmiteLean.Highways.blank _).symm
  have least := checkLeast_sound (valid_blank _) hp hd tr (by rw [← eq]; exact test)
  let h : Plan (ant b) blank := ⟨T,p,b.drift,valid_blank _,hp,hd,tr,least.2⟩
  have ok : checkMinimum h.keys m = true := by rw [eq] at count; exact count
  refine ⟨tr,least,⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c ok⟩,?_⟩
  obtain ⟨K,clear⟩ := h.clear_exists
  have eq := h.rotation_iff (fun _ _ _ => rfl) (h.minimum_of_check clear ok)
  rw [rot] at eq
  have no := mt eq.mp (by decide : ¬ false = true)
  exact ⟨K,fun r valid same => ⟨h.uniform clear no valid same,
    h.least_rigid (PowerTransfer.alphabet b.word) clear no valid same⟩⟩

open TurmiteLean.Highways
attribute [local irreducible] orbit

structure RigidProof (c : Claim) : Prop where
  positive : 0 < c.lag
  moves : c.drift ≠ (0,0)
  primitive : AtlasCohort.primitive c.word.turns = true
  noPhase : rotationTest (ant c.band) c.visits = false
  classified : Classified c.band TurmiteInterop.blank c.obs c.lag c.visits false
  boundary : Boundary c.band c.lag c.pos c.obs
  events : Translation.Events c.word c.drift c.lag c.obs
  tail : ∀ i, Good c.word (c.obs+i) c.lag c.drift ↔ c.delay ≤ i
  runs : boxes c

theorem certifyRigid {c : Claim} {xs D : List Cell} {B : Panel} {plan : List Profile} {key : Cell}
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0)) (primitive : AtlasCohort.primitive c.word.turns = true)
    (no : rotationTest (ant c.band) c.visits = false) (bd : Boundary c.band c.lag c.pos c.obs)
    (walk : Path c.word c.obs c.lag xs) (inv : Inventory c.word c.obs c.lag c.drift B D)
    (pose : Aligned c.band c.lag c.obs ∧ SameHead c.band c.lag c.obs)
    (rays : (xs.all fun x => decide (B.Inside x ∧ height D (single x) c.drift = 0)) = true)
    (least : checkLeast xs c.drift c.lag = true)
    (minimum : TurmiteInterop.Itinerary.Grouped.check (xs.reverse.map (driftKey c.drift)) c.visits key = true)
    (fits : (plan.all fun g => g.check B c.lag (xs ++ xs.map (shift c.drift 1))) = true)
    (all : covers c.lag (compile c.drift D plan) = true)
    (step : (compile c.drift D plan).all (stepAt c.lag c.delay) = true)
    (find : ((List.range c.lag).all fun i =>
        (plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop))).isSome) = true)
    (runs : 1 + changes (panelAt B plan) (c.lag-1) = c.boxes) : RigidProof c := by
  have ev := events hp hd walk inv pose rays
  have profile := sound ev hp hd inv walk plan fits all
  refine ⟨hp,hd,primitive,no,rigid_from_rays ev hp hd walk least (Grouped.sound minimum) no,
    bd,ev,final_interval profile step,⟨panelAt B plan,?_,runs⟩⟩
  intro i hi
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp find i (List.mem_range.mpr hi))
  have m := List.mem_of_find?_eq_some e
  have valid := List.find?_some e
  obtain ⟨lo,up⟩ := of_decide_eq_true valid
  unfold panelAt
  rw [e]
  exact ((Profile.sound (walk.twice ev) (List.all_eq_true.mp fits g m)).2.2 i lo up).1

theorem RigidProof.clock {c : Claim} (h : RigidProof c) (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions c.word v q S) ↔ c.pos ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses c.word v q S) ↔ c.pos+1 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn c.word (t+q) = relativeTurn c.word t) ↔ c.pos+1 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events c.word v q S) ↔ c.obs ≤ S) ∧
    ((∃ q v, Good c.word S q v) ↔ c.atBox ≤ S) := by
  obtain ⟨p,b,e⟩ := h.boundary.onsets h.events
  have pose := any_pose_iff h.positive b S
  have events := any_event_iff h.positive e S
  refine ⟨any_position_iff h.positive p S,pose,?_,events,?_⟩
  · have base := (p _).mpr (Nat.le_refl _)
    rw [← pose]
    constructor
    · rintro ⟨q,hq,t⟩
      obtain ⟨v,hv⟩ := (TurnGeometry.turns_iff_pose (T := S) (q := q) h.moves base).mp t
      exact ⟨q,v,hq,hv⟩
    · rintro ⟨q,v,hq,t⟩
      exact ⟨q,hq,(TurnGeometry.turns_iff_pose (T := S) (q := q) h.moves base).mpr ⟨v,t⟩⟩
  · constructor
    · rintro ⟨q,v,W,r⟩
      have lo := events.mp ⟨q,v,r.positive,r.readings⟩
      obtain ⟨m,hm,rfl,rfl⟩ := h.classified.allowed r.positive
        (T := S) (v := v) (fun t ht => congrArg Reading.cell (r.readings t ht))
      obtain ⟨U,u⟩ := Rectangle.hull_exists c.word S h.positive
      have one : Good c.word S c.lag c.drift :=
        ⟨_,r.reduce_lag ((e S).mpr lo) h.positive h.moves hm u⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact Nat.add_le_add_left ((h.tail i).mp one) _
    · intro late
      unfold Claim.atBox at late
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show c.obs ≤ S by omega)
      exact ⟨_,_,(h.tail i).mpr (by omega)⟩

end AtlasFrontier.Short26
