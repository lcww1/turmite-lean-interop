import TurmiteInterop.Geometry

/-! Recovering a short path from partial endpoint information.

Forget the rule at each move and allow either turn. Keep the pose and
watch only a finite list of phases. Any real trajectory must survive
this relaxation. If a unique turn sequence survives, the starting
phases can be tested only where the sequence needs them. -/
namespace AtlasFrontier.GainTwentyFour.Probe
open TurmiteInterop
set_option autoImplicit false
set_option maxRecDepth 65536

structure Pose where
  cell : Cell
  face : Side
  deriving DecidableEq

def pose (s : State) : Pose := ⟨s.cell,s.heading⟩

def next (q : Pose) (r : Rotor) : Pose :=
  let d := Parity.turn r q.face
  ⟨neighbour q.cell d,d⟩

def turns (w : Word) (s : State) : Nat → List Rotor
  | 0 => []
  | n+1 => letter w s.read :: turns w (step w s) n

structure Display where
  head : Pose
  phases : List (Cell × Nat)
  deriving DecidableEq

def showAt (zs : List Cell) (s : State) : Display :=
  ⟨pose s,zs.map fun z => (z,s.symbols z)⟩

def advance (m : Nat) (p : Display) (r : Rotor) : Display :=
  ⟨next p.head r, p.phases.map fun (z,c) => (z, if z = p.head.cell then (c+1)%m else c)⟩

theorem projects (w : Word) (zs : List Cell) (s : State) :
    advance w.turns.length (showAt zs s) (letter w s.read) = showAt zs (step w s) := by
  simp only [advance,showAt,Display.mk.injEq,List.map_map]
  refine ⟨rfl,?_⟩
  apply List.map_congr_left
  intro z _
  simp only [pose,Function.comp_apply,step]
  by_cases eq : z = s.cell
  · subst z; simp [State.read]
  · simp [eq]

def paths (m : Nat) (goal : Display) : Nat → Display → List (List Rotor)
  | 0, p => if p = goal then [[]] else []
  | n+1,p =>
    (paths m goal n (advance m p .left)).map (.left :: ·) ++
    (paths m goal n (advance m p .right)).map (.right :: ·)

theorem step_first (w : Word) (s : State) (n : Nat) :
    walk w s (n+1) = walk w (step w s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step w) ih

theorem retained (w : Word) (zs : List Cell) (s : State) (n : Nat) :
    turns w s n ∈ paths w.turns.length (showAt zs (walk w s n)) n (showAt zs s) := by
  induction n generalizing s with
  | zero => simp [paths,turns,walk]
  | succ n ih =>
    rw [step_first,turns,paths,List.mem_append]
    have h := ih (step w s)
    rw [← projects] at h
    cases r : letter w s.read with
    | left => rw [r] at h; exact Or.inl (List.mem_map_of_mem h)
    | right => rw [r] at h; exact Or.inr (List.mem_map_of_mem h)

def finish (q : Pose) : List Rotor → Pose
  | [] => q
  | r :: rs => finish (next q r) rs

def script (q : Pose) : List Rotor → List (Cell × Rotor)
  | [] => []
  | r :: rs => (q.cell,r) :: script (next q r) rs

def sites (q : Pose) (rs : List Rotor) := (script q rs).map Prod.fst

/-- When a path never departs twice from a site, the necessary and
sufficient test reads only the initial turn at each departure site. -/
theorem turns_iff (w : Word) (s : State) (rs : List Rotor)
    (once : (sites (pose s) rs).Nodup) :
    turns w s rs.length = rs ↔
      ∀ e ∈ script (pose s) rs, letter w (s.symbols e.1) = e.2 := by
  induction rs generalizing s with
  | nil => simp [turns,script]
  | cons r rs ih =>
    rw [List.length_cons,turns,List.cons.injEq,script,List.forall_mem_cons]
    rw [sites,script,List.map_cons,List.nodup_cons] at once
    have away : ∀ e ∈ script (next (pose s) r) rs, e.1 ≠ s.cell :=
      fun e h eq => once.1 (List.mem_map.mpr ⟨e,h,eq⟩)
    have tail (right : letter w s.read = r) :
        pose (step w s) = next (pose s) r := by rw [← right]; rfl
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,?_⟩
      have h := (ih (step w s) (by rw [tail a]; exact once.2)).mp b
      rw [tail a] at h
      intro e he
      simpa only [step,ite_eq_right (away e he)] using h e he
    · rintro ⟨a,b⟩
      refine ⟨a,(ih (step w s) (by rw [tail a]; exact once.2)).mpr ?_⟩
      rw [tail a]
      intro e he
      simpa only [step,ite_eq_right (away e he)] using b e he

theorem endpoint (w : Word) (s : State) (rs : List Rotor)
    (once : (sites (pose s) rs).Nodup) (ok : turns w s rs.length = rs) :
    pose (walk w s rs.length) = finish (pose s) rs ∧
    ∀ z, (walk w s rs.length).symbols z =
      if z ∈ sites (pose s) rs then (s.symbols z + 1)%w.turns.length else s.symbols z := by
  induction rs generalizing s with
  | nil => simp [finish,sites,script,walk]
  | cons r rs ih =>
    rw [List.length_cons,turns,List.cons.injEq] at ok
    rw [sites,script,List.map_cons,List.nodup_cons] at once
    have eq : pose (step w s) = next (pose s) r := by rw [← ok.1]; rfl
    have h := ih (step w s) (by rw [eq]; exact once.2) ok.2
    rw [eq] at h
    rw [List.length_cons,step_first,finish,sites,script,List.map_cons]
    refine ⟨h.1,fun z => ?_⟩
    simp only [h.2,sites,List.mem_cons]
    by_cases hit : z = s.cell
    · subst z
      have off : s.cell ∉ (script (next (pose s) r) rs).map Prod.fst := once.1
      simp only [off,ite_false]
      simp [pose,step,State.read]
    · by_cases old : z ∈ (script (next (pose s) r) rs).map Prod.fst
      · simp only [old,or_true,ite_true,step,ite_eq_right hit]
      · have off : z ≠ (pose s).cell := hit
        simp only [old,or_false,off,ite_false,step,ite_eq_right hit]

end AtlasFrontier.GainTwentyFour.Probe
