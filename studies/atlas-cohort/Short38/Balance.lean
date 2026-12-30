import Short62.Census
import Short38.Edges
import Short62.Other

/-! Link the geometric identity to the existing proof-carrying records. -/
namespace AtlasFrontier.Short38
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open Short62 LastFailure Rectangle LastFailure.Edges TurmiteInterop.Replay
set_option autoImplicit false
set_option maxHeartbeats 8000000
attribute [local irreducible] orbit

def Windows (r : Record) (f : Nat → Panel) :=
  ∀ i, i ≤ r.c.lag → Hull r.c.word (r.c.obs+i) r.c.lag (f i)

def wrap (r : Record) := if r.contains then 0 else 1
def pairedCount (r : Record) := r.c.cap - r.c.boxes - wrap r

/-- An empirical statement, to be proved separately for each roster.
The wrap can only change where the previous cell is omitted. -/
def Matches (r : Record) := ∀ f, Windows r f →
  changed (f (r.c.lag-1)) (f r.c.lag) = wrap r

def candidate (r : Record) := r.contains && !atCap r

variable {r : Record} {f : Nat → Panel}

theorem same {w : Word} {p T : Nat} {U V : Panel} (hp : 0 < p)
    (u : Hull w T p U) (v : Hull w T p V) : U = V :=
  panel_equal (u.cover 0 hp) (u.minimal _ (panel_closed _) v.cover)
    (v.minimal _ (panel_closed _) u.cover)

theorem Windows.last (h : Windows r f) :
    f r.c.lag = Edges.moved r.c.drift r.box :=
  periodic r.proof.positive (w := r.c.word) (T := r.c.obs)
    (fun t ht => congrArg Reading.cell (r.proof.events t ht))
    r.tight (h r.c.lag (Nat.le_refl _))

theorem windows (r : Record) : ∃ f, Windows r f := by
  let h (i : Nat) := hull_exists r.c.word (r.c.obs+i) r.proof.positive
  exact ⟨fun i => Classical.choose (h i),fun i _ => Classical.choose_spec (h i)⟩

theorem Windows.runs (h : Windows r f) :
    1 + changes f (r.c.lag-1) = r.c.boxes := by
  obtain ⟨g,hg,e⟩ := r.proof.runs
  have eq (n : Nat) (lt : n < r.c.lag) : f n = g n :=
    same r.proof.positive (h n (Nat.le_of_lt lt)) (hg n lt)
  have count (n : Nat) (lt : n < r.c.lag) : changes f n = changes g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [changes,changes,ih (by omega),eq _ lt,eq n (by omega)]
  have := r.proof.positive
  rw [count _ (by omega),e]

theorem Windows.balance (h : Windows r f) :
    r.c.boxes + changed (f (r.c.lag-1)) (f r.c.lag) +
    doubles r.c.word r.c.obs r.c.lag f r.c.lag = r.c.cap := by
  rw [← h.runs]
  exact accounting r.proof.positive
    (fun t ht => congrArg Reading.cell (r.proof.events t ht)) f h

theorem routine (ok : candidate r = false) : Matches r := by
  intro f h
  by_cases inside : r.contains = true
  · simp [candidate,inside,atCap] at ok
    have := h.balance
    simp only [wrap,inside,ite_true]
    omega
  have off : ¬ r.box.Inside r.prev := fun k => inside (decide_eq_true k)
  have pos := r.proof.positive
  have first := r.proof.boundary.ordered
  have last := (h (r.c.lag-1) (by omega)).cover 0 pos
  have clock : r.c.obs-1+1 = r.c.obs := by omega
  have tr : Translation.Events r.c.word r.c.drift r.c.lag (r.c.obs-1+1) := by
    rw [clock]; exact r.proof.events
  rw [show r.c.obs+(r.c.lag-1)+0=r.c.obs-1+r.c.lag by omega,
      predecessor_position tr,r.previous] at last
  rw [wrap,ite_eq_right inside,changed]
  split
  · next eq =>
    rw [h.last] at eq
    simp only [Panel.Inside,shift,Int.natCast_one,Int.one_mul,Edges.moved] at last eq off
    omega
  · rfl

theorem remaining {a : Snapshot} {g : Frame} {xs : List Cell}
    (start : g.Segment (ant r.c.band) initial a r.c.obs)
    (path : trace r.c.band g r.c.lag a = some xs) (b : Profile)
    (ok : b.check b.box r.c.lag (xs ++ xs.map (shift r.c.drift 1)) = true)
    (stop : b.stop = r.c.lag)
    (coincide : b.box = Edges.moved r.c.drift r.box)
    (inside : r.contains = true) : Matches r := by
  have walk : Path r.c.word r.c.obs r.c.lag xs := trace_sound start path
  obtain ⟨lo,_,t⟩ := Profile.sound (walk.twice r.proof.events) ok
  have u := (t (r.c.lag-1) (by omega) (by omega)).1
  intro f h
  rw [same r.proof.positive (h (r.c.lag-1) (by omega)) u,coincide,h.last]
  simp [wrap,changed,inside]

end AtlasFrontier.Short38
