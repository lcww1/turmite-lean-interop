import Short38.Balance
import Short62.Spectrum

/-! A certified first passing rectangle. The first success is attained at
the base lag and no other lag can beat it. Later failures are permitted. -/
namespace AtlasFrontier.Short16
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure Rectangle LastFailure.Edges
set_option autoImplicit false
attribute [local irreducible] orbit

structure Entry where
  c : Claim
  prev : Cell
  face : Side
  box : Panel
  positive : 0 < c.lag
  moves : c.drift ≠ (0,0)
  primitive : AtlasCohort.primitive c.word.turns = true
  alternative : LeastAlternative c
  classified : Classified c.band TurmiteInterop.blank c.obs c.lag c.visits true
  boundary : Boundary c.band c.lag c.pos c.obs
  events : Translation.Events c.word c.drift c.lag c.obs
  attained : Good c.word c.atBox c.lag c.drift
  lower : ∀ S, (∃ q v, Good c.word S q v) → c.atBox ≤ S
  runs : boxes c
  previous : (orbit c.word (c.obs-1)).cell = prev
  heading : (orbit c.word c.obs).heading = face
  tight : Hull c.word c.obs c.lag box

def liftRecord (r : Record) : Entry :=
  ⟨r.c,r.prev,r.face,r.box,r.proof.positive,r.proof.moves,r.proof.primitive,
   r.proof.alternative,r.proof.classified,r.proof.boundary,r.proof.events,
   (r.proof.rectangle r.c.atBox).mpr (Nat.le_refl _),fun s => (r.proof.any_rectangle s).mp,
   r.proof.runs,r.previous,r.heading,r.tight⟩

namespace Entry
variable (r : Entry)

def contains := decide (r.box.Inside r.prev)
def component := along r.c.drift r.face
def extra := !r.contains && !(r.c.delay == 0)
def wrap := if r.contains then 0 else 1
def pairedCount := r.c.cap - r.c.boxes - r.wrap

/-- All four clocks, including the any-lag minimum for rectangles. -/
theorem clocks (S : Nat) :
    ((∃ q v, 0 < q ∧ Translation.Positions r.c.word v q S) ↔ r.c.pos ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Poses r.c.word v q S) ↔ r.c.pos+1 ≤ S) ∧
    ((∃ q, 0 < q ∧ ∀ t, S ≤ t → relativeTurn r.c.word (t+q) = relativeTurn r.c.word t) ↔
      r.c.pos+1 ≤ S) ∧
    ((∃ q v, 0 < q ∧ Translation.Events r.c.word v q S) ↔ r.c.obs ≤ S) ∧
    Good r.c.word r.c.atBox r.c.lag r.c.drift ∧
    ((∃ q v, Good r.c.word S q v) → r.c.atBox ≤ S) := by
  obtain ⟨p,b,e⟩ := r.boundary.onsets r.events
  have pose := any_pose_iff r.positive b S
  refine ⟨any_position_iff r.positive p S,pose,?_,any_event_iff r.positive e S,r.attained,r.lower S⟩
  have base := (p _).mpr (Nat.le_refl _)
  rw [← pose]
  constructor
  · rintro ⟨q,hq,t⟩
    obtain ⟨v,tr⟩ := (TurnGeometry.turns_iff_pose (T := S) (q := q) r.moves base).mp t
    exact ⟨q,v,hq,tr⟩
  · rintro ⟨q,v,hq,h⟩
    exact ⟨q,hq,(TurnGeometry.turns_iff_pose (T := S) (q := q) r.moves base).mpr ⟨v,h⟩⟩

def Windows (f : Nat → Panel) :=
  ∀ i, i ≤ r.c.lag → Hull r.c.word (r.c.obs+i) r.c.lag (f i)

theorem windows : ∃ f, r.Windows f := by
  let h (i : Nat) := hull_exists r.c.word (r.c.obs+i) r.positive
  exact ⟨fun i => Classical.choose (h i),fun i _ => Classical.choose_spec (h i)⟩

theorem accounting {f : Nat → Panel} (h : r.Windows f) :
    r.c.boxes + changed (f (r.c.lag-1)) (f r.c.lag) +
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.c.cap := by
  obtain ⟨g,hg,e⟩ := r.runs
  have eq (n : Nat) (lt : n < r.c.lag) : f n = g n :=
    Short38.same r.positive (h n (Nat.le_of_lt lt)) (hg n lt)
  have num (n : Nat) (lt : n < r.c.lag) : changes f n = changes g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [changes,changes,ih (by omega),eq _ lt,eq n (by omega)]
  have := r.positive
  rw [← e,← num _ (by omega)]
  exact Edges.accounting r.positive
    (fun t ht => congrArg Reading.cell (r.events t ht)) f h

end Entry

def count (rs : List Entry) : Counts where
  words := rs.length
  moves := (rs.map fun r => r.c.obs+r.c.lag).sum
  departures := (rs.map fun r => r.c.lag).sum
  boxes := (rs.map fun r => r.c.boxes).sum
  bound := (rs.map fun r => r.c.cap).sum
  delayedReads := rs.countP (fun r => decide (r.c.pos+1 < r.c.obs))
  instant := rs.countP (fun r => r.c.delay == 0)
  fourTimes := rs.countP (fun r => decide (r.c.pos+1 < r.c.obs) && !(r.c.delay == 0))
  sharp := rs.countP (fun r => r.c.boxes == r.c.cap)
  longWait := rs.countP (fun r => decide (r.c.lag < r.c.delay))

def unique (rs : List Entry) := (rs.map fun r => r.c.spelling).Nodup
instance (rs : List Entry) : Decidable (unique rs) := by unfold unique; infer_instance

end AtlasFrontier.Short16
