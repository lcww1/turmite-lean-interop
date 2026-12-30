import GainTwentyFour.Family
import GainSixteen.SeedOnsets

/-! All 729 seeds follow the same path with the same incoming headings.
Their old phases identify them during the first twelve moves, and their
readings agree forever after that. -/
namespace AtlasFrontier.GainTwentyFour.Columns
open TurmiteInterop TurmiteLean.Highways.Frontier
open LastFailure.LLRRLLR GainSixteen
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private theorem head_prefix (s : State) (n i : Nat) (le : i ≤ n) :
    Probe.pose (walk w s i) = Probe.finish (Probe.pose s) ((Probe.turns w s n).take i) := by
  induction n generalizing s i with
  | zero => rw [show i=0 by omega]; rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Probe.step_first,Probe.turns,List.take_succ_cons,Probe.finish]
      exact ih (step w s) i (by omega)

private theorem old_off (s : State) (t : Nat) (z : Cell)
    (off : ∀ i, i < t → z ≠ pos w s i) : ink w s t z = s.symbols z := by
  induction t with
  | zero => rfl
  | succ t ih => rw [next_ink,ite_eq_right (off _ (by omega)),ih (fun i hi => off i (by omega))]

/-- A successful approach can have arbitrary marks outside the guard. -/
structure Candidate (s : State) : Prop where
  valid : Valid w s
  early : Early s
  hit : Target (walk w s 62)

theorem candidate (n : Fin 729) : Candidate (family n) := by
  obtain ⟨ok,_,h,_⟩ := prepared (column (readCode n))
  exact ⟨ok,h,enters n⟩

variable {s : State}

theorem Candidate.first (c : Candidate s) (i : Nat) (le : i ≤ 12) :
    Probe.pose (walk w s i) = Probe.finish top (descent.take i) := by
  have turn := (right_test c.early c.valid).mpr ((target_iff c.early c.valid).mp c.hit).2
  rw [head_prefix _ 12 _ le,turn,c.early.head]

theorem first (n : Fin 729) (i : Nat) (le : i ≤ 12) :
    Probe.pose (walk w (family n) i) = Probe.finish top (descent.take i) :=
  (candidate n).first i le

def site (i : Nat) := (Probe.finish top (descent.take i)).cell

theorem Candidate.old_at (c : Candidate s) (i : Nat) (lt : i < 12) :
    old w s i = s.symbols (site i) := by
  have once : ∀ k : Fin 12, ((List.range k).all fun j =>
      decide (site k ≠ site j)) = true := by decide +kernel
  have eq : pos w s i = site i := congrArg Probe.Pose.cell (c.first i (by omega))
  change ink w _ _ (pos w s i) = _
  rw [eq,old_off]
  intro j hj same
  have miss := of_decide_eq_true (List.all_eq_true.mp (once ⟨i,lt⟩) j (List.mem_range.mpr hj))
  exact miss (same.trans (congrArg Probe.Pose.cell (c.first j (by omega))))

/-- From the bottom of the stripe upwards, the recording times are
11, 10, 7, 6, 3, 2. -/
def tick (i : Fin 6) : Nat := 11 - (4*(i.val/2) + i.val%2)

theorem Candidate.recorded (c : Candidate s) (i : Fin 6) :
    old w s (tick i) = s.symbols (atRow i) := by
  have timing : ∀ k, tick k < 12 ∧ site (tick k) = atRow k := by decide +kernel
  rw [c.old_at _ (timing i).1,(timing i).2]

theorem recorded (n : Fin 729) (i : Fin 6) :
    old w (family n) (tick i) = (column (readCode n) i).val :=
  ((candidate n).recorded i).trans (on_stripe _ _)

theorem distinguished {n m : Fin 729} (diff : n ≠ m) :
    ∃ i, i < 12 ∧ old w (family n) i ≠ old w (family m) i := by
  apply Classical.byContradiction
  intro no
  have same (i : Fin 6) : column (readCode n) i = column (readCode m) i := by
    apply Fin.ext
    rw [← recorded,← recorded]
    exact Classical.byContradiction (fun h => no ⟨tick i,by unfold tick; omega,h⟩)
  exact diff (distinct (congrArg seed (funext same)))

private theorem lift (s : State) : ∃ a, PowerTransfer.state a = s := by
  obtain ⟨x,d,f⟩ := s
  cases d
  · exact ⟨⟨x,.north,f⟩,rfl⟩
  · exact ⟨⟨x,.east,f⟩,rfl⟩
  · exact ⟨⟨x,.south,f⟩,rfl⟩
  · exact ⟨⟨x,.west,f⟩,rfl⟩

private theorem project (a : TurmiteLean.Highways.State) (n : Nat) :
    walk w (PowerTransfer.state a) n = PowerTransfer.state (runFrom band.word a n) := by
  induction n with
  | zero => rfl
  | succ i ih => rw [walk,ih,PowerTransfer.step_eq]; rfl

private theorem lift_target {a : TurmiteLean.Highways.State} (hit : Target (PowerTransfer.state a)) :
    band.Entry start a := by
  refine ⟨by rw [shift_zero]; exact congrArg Probe.Pose.cell hit.1,?_,fun z hz => ?_⟩
  · have eq : PowerTransfer.side a.heading = PowerTransfer.side start.face :=
      congrArg Probe.Pose.face hit.1
    cases h : a.heading <;> first | rfl | (rw [h] at eq; contradiction)
  rw [shift_zero]
  exact hit.2 z hz

theorem Candidate.classification (c : Candidate s) (painted : Painted s) :
    Classified band s 62 204 1 true := by
  obtain ⟨a,rfl⟩ := lift s
  have hit := c.hit
  rw [project] at hit
  exact Seeds.evidence.classify c.valid painted (lift_target hit)

theorem classification (n : Fin 729) : Classified band (family n) 62 204 1 true :=
  (candidate n).classification (prepared _).2.1

private theorem same_future {a : TurmiteLean.Highways.State} (hit : band.Entry start a)
    (n : Nat) :
    (runFrom band.word a n).observe = (runFrom band.word (Seeds.arrived true) n).observe := by
  let j := n%204
  let k := n/204
  have lt : j < 204 := Nat.mod_lt _ (by decide)
  have leg : Seeds.narrow.Leg start finish 204 := Zone.leg (by decide +kernel)
  have obs (s : TurmiteLean.Highways.State) (entry : band.Entry start s) :
      (runFrom band.word s n).observe =
      translate band.drift k (runFrom Seeds.narrow.word (Seeds.narrow.expand start) j).observe := by
    have m := walk_matches Seeds.narrow.word (Seeds.restrict_entry entry) j
      (fun i hi => leg.zone i (by omega))
    have e := matches_observe m (leg.zone j lt)
    simp only [translate,shift_zero,TurmiteLean.Highways.State.observe] at e
    change (runFrom band.word s j).observe =
      (runFrom Seeds.narrow.word (Seeds.narrow.expand start) j).observe at e
    have h := (Seeds.evidence.continuation _ entry).2.2 k j lt
    rw [show 204*k+j = n from Nat.div_add_mod n 204,e] at h
    exact h
  exact (obs _ hit).trans (obs _ (Seeds.entrance true)).symm

theorem after (s : State) (n m : Nat) :
    walk w s (n+m) = walk w (walk w s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (step w) ih

theorem Candidate.origin (c : Candidate s) :
    ∃ a, band.Entry start a ∧ ∀ j,
      walk w s (62+j) = PowerTransfer.state (runFrom band.word a j) := by
  obtain ⟨a,eq⟩ := lift (walk w s 62)
  have h := c.hit
  rw [← eq] at h
  refine ⟨a,lift_target h,?_⟩
  intro j
  rw [after,← eq,project]

attribute [local irreducible] walk runFrom

/-- Compare each new seed after twelve moves with the earlier phase-four
seed after two moves. This transfers all future observations. -/
theorem Candidate.reference (c : Candidate s) (i : Nat) :
    let a := walk w s (12+i)
    let b := walk w (Seeds.initialState true) (2+i)
    Probe.pose a = Probe.pose b ∧ a.read = b.read := by
  dsimp only
  by_cases early : i < 50
  · have matched := (match_iff c.early c.valid).mpr ((target_iff c.early c.valid).mp c.hit)
    have x := Ray.reference.observation matched (by omega : i < 254)
    have y := Ray.reference.observation (Seeds.panel_match true) (by omega : i < 254)
    rw [after,after (Seeds.initialState true) 2]
    exact ⟨Probe.Pose.mk.injEq .. |>.mpr ⟨x.1.trans y.1.symm,x.2.1.trans y.2.1.symm⟩,
           x.2.2.trans y.2.2.symm⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  rw [← Nat.add_assoc,← Nat.add_assoc,after _ 62,after _ 52,Seeds.reaches]
  obtain ⟨a,eq⟩ := lift (walk w s 62)
  have hit := c.hit
  rw [← eq] at hit ⊢
  rw [project,project]
  have e := same_future (lift_target hit) j
  exact ⟨Probe.Pose.mk.injEq .. |>.mpr ⟨congrArg TurmiteLean.Highways.Reading.cell e,
    congrArg PowerTransfer.side (congrArg TurmiteLean.Highways.Reading.heading e)⟩,
    congrArg TurmiteLean.Highways.Reading.symbol e⟩

theorem reference (n : Fin 729) (i : Nat) :
    let a := walk w (family n) (12+i)
    let b := walk w (Seeds.initialState true) (2+i)
    Probe.pose a = Probe.pose b ∧ a.read = b.read :=
  (candidate n).reference i

theorem Candidate.same {u : State} (c : Candidate s) (d : Candidate u) (i : Nat) :
    Probe.pose (walk w s i) = Probe.pose (walk w u i) ∧
    (12 ≤ i → old w s i = old w u i) := by
  by_cases h : i < 12
  · exact ⟨(c.first i (by omega)).trans (d.first i (by omega)).symm,fun le => by omega⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  exact ⟨(c.reference j).1.trans (d.reference j).1.symm,
         fun _ => (c.reference j).2.trans (d.reference j).2.symm⟩

theorem same (n m : Fin 729) (i : Nat) :
    Probe.pose (walk w (family n) i) = Probe.pose (walk w (family m) i) ∧
    (12 ≤ i → old w (family n) i = old w (family m) i) :=
  (candidate n).same (candidate m) i

end AtlasFrontier.GainTwentyFour.Columns
