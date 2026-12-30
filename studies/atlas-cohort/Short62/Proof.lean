import Short62.Boundary
import LastFailure.Profiles
import LastFailure.Complexity

/-! A certificate that one delay describes the entire set of successful
rectangle starts. Check the two sides of the threshold on each span.
The argument allows delays longer than the period. -/
namespace AtlasFrontier.Short62
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open LastFailure TurmiteInterop.Itinerary Rectangle
set_option autoImplicit false

structure Claim where
  band : Zone
  pos : Nat
  obs : Nat
  lag : Nat
  visits : Nat
  alt : Nat
  delay : Nat
  boxes : Nat

def Claim.word (c : Claim) := c.band.word
def Claim.drift (c : Claim) := c.band.drift
def Claim.atBox (c : Claim) := c.obs + c.delay

variable {w : Word} {p T h : Nat} {d : Cell} {rows : List Row}

def stepAt (p h : Nat) (a : Row) : Bool :=
  decide (h ≤ a.lo+p*a.cycles ∧
    (a.cycles ≠ 0 → a.stop+p*(a.cycles-1) ≤ h))

/-- All successes on this tail form a final interval, with the specified
first element. The lower bound checks the last failure, when present. -/
theorem final_interval (cert : Correct w T p d rows) (ok : rows.all (stepAt p h) = true)
    (i : Nat) : Good w (T+i) p d ↔ h ≤ i := by
  obtain ⟨a,m,lo,hi⟩ := cert.cover (i%p) (Nat.mod_lt _ cert.positive)
  have pass := List.all_eq_true.mp ok a m
  unfold stepAt at pass
  obtain ⟨early,late⟩ := of_decide_eq_true pass
  have eq := Nat.mod_add_div i p
  have path := (cert.valid a m).2.2 (i%p) lo hi (i/p)
  rw [Nat.add_assoc,eq] at path
  rw [path]
  constructor
  · intro g
    have := Nat.mul_le_mul_left p g
    omega
  intro g
  apply Nat.le_of_not_lt
  intro lt
  have bound := late (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))
  have := Nat.mul_le_mul_left p (show i/p ≤ a.cycles-1 by omega)
  omega

def panelAt (B : Panel) (plan : List Profile) (i : Nat) :=
  match plan.find? (fun g => decide (g.lo ≤ i ∧ i < g.stop)) with
  | none => B
  | some g => g.box

def boxes (c : Claim) :=
  ∃ f : Nat → Panel, (∀ i, i < c.lag → Hull c.word (c.obs+i) c.lag (f i)) ∧
    1 + changes f (c.lag-1) = c.boxes

def phase (b : Zone) (m a : Nat) := decide (∀ j : Fin m,
  TurmiteInterop.letter (ant b) ((a+j.val) % (ant b).turns.length) =
  TurmiteInterop.letter (ant b) (j.val % (ant b).turns.length))

theorem phase_iff (b : Zone) (m a : Nat) : phase b m a = true ↔ Agrees (ant b) m a := by
  rw [phase,decide_eq_true_eq]
  exact ⟨fun yes i hi => yes ⟨i,hi⟩,fun yes j => yes j.val j.isLt⟩

def LeastAlternative (c : Claim) :=
  0 < c.alt ∧ c.alt < (ant c.band).turns.length ∧ Agrees (ant c.band) c.visits c.alt ∧
    ∀ a, 0 < a → a < c.alt → ¬ Agrees (ant c.band) c.visits a

def checkAlt (c : Claim) : Bool :=
  decide (0 < c.alt ∧ c.alt < (ant c.band).turns.length) && phase c.band c.visits c.alt &&
    (List.range c.alt).all fun a => a == 0 || !phase c.band c.visits a

theorem alt_sound {c : Claim} (test : checkAlt c = true) : LeastAlternative c := by
  simp only [checkAlt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨l,r⟩,mem⟩,least⟩ := test
  refine ⟨l,r,(phase_iff ..).mp mem,?_⟩
  intro a ha h yes
  have no := (least a h).resolve_left (by omega)
  rw [(phase_iff ..).mpr yes] at no
  contradiction

structure Proved (c : Claim) : Prop where
  positive : 0 < c.lag
  moves : c.drift ≠ (0,0)
  primitive : AtlasCohort.primitive c.word.turns = true
  alternative : LeastAlternative c
  classified : Classified c.band TurmiteInterop.blank c.obs c.lag c.visits true
  boundary : Boundary c.band c.lag c.pos c.obs
  events : Translation.Events c.word c.drift c.lag c.obs
  tail : ∀ i, Good c.word (c.obs+i) c.lag c.drift ↔ c.delay ≤ i
  runs : boxes c

/-- All the geometric data here are proposals. The two semantic inputs
are a blank replay and its interval of comparisons. -/
theorem certify {c : Claim} {xs D : List Cell} {B : Panel} {plan : List Profile} {key : Cell}
    (hp : 0 < c.lag) (hd : c.drift ≠ (0,0)) (primitive : AtlasCohort.primitive c.word.turns = true)
    (alt : checkAlt c = true) (bd : Boundary c.band c.lag c.pos c.obs)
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
    (runs : 1 + changes (panelAt B plan) (c.lag-1) = c.boxes) : Proved c := by
  have ev := events hp hd walk inv pose rays
  have profile := sound ev hp hd inv walk plan fits all
  have a := alt_sound alt
  have rot := (rotationTest_iff (ant c.band) c.visits).mpr ⟨c.alt,a.1,a.2.1,a.2.2.1⟩
  refine ⟨hp,hd,primitive,a,classify ev hp hd walk least (Grouped.sound minimum) rot,
    bd,ev,final_interval profile step,⟨panelAt B plan,?_,runs⟩⟩
  intro i hi
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp find i (List.mem_range.mpr hi))
  have m := List.mem_of_find?_eq_some e
  have valid := List.find?_some e
  obtain ⟨lo,up⟩ := of_decide_eq_true valid
  unfold panelAt
  rw [e]
  exact ((Profile.sound (walk.twice ev) (List.all_eq_true.mp fits g m)).2.2 i lo up).1

end AtlasFrontier.Short62
