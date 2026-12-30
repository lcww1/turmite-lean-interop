import Short62.Spectrum
import Short62.Immediate

/-! Attach measured geometry to a proof, so that the counts in the
summary are about the actual walks. -/
namespace AtlasFrontier.Short62
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier TurmiteInterop.Replay
open LastFailure Rectangle
set_option autoImplicit false
attribute [local irreducible] orbit

def Claim.cap (c : Claim) := 1+2*(c.drift.1.natAbs+c.drift.2.natAbs)
def Claim.spelling (c : Claim) := String.ofList (c.word.turns.map fun r => if r == .left then 'L' else 'R')

structure Record where
  c : Claim
  prev : Cell
  face : Side
  box : Panel
  proof : Proved c
  previous : (orbit c.word (c.obs-1)).cell = prev
  heading : (orbit c.word c.obs).heading = face
  tight : Hull c.word c.obs c.lag box

private theorem same {a b : Side} (eq : PowerTransfer.side a = PowerTransfer.side b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

def record {c : Claim} {a b : Snapshot} {f : Frame} {xs : List Cell}
    (e : Proved c) (h : Side)
    (prev : f.Segment (ant c.band) initial a (c.obs-1))
    (start : f.Segment (ant c.band) initial b c.obs)
    (head : PowerTransfer.side h = b.heading)
    (path : trace c.band f c.lag b = some xs) (g : Profile)
    (ok : g.check g.box c.lag (xs ++ xs.map (shift c.drift 1)) = true)
    (lo : g.lo = 0) : Record := by
  have walk : Path c.word c.obs c.lag xs := trace_sound start path
  obtain ⟨lt,_,yes⟩ := Profile.sound (walk.twice e.events) ok
  refine ⟨c,a.cell,h,g.box,e,(Comparison.state_at prev).1,same ?_,?_⟩
  · exact (Comparison.state_at start).2.1.trans head.symm
  · exact (yes 0 (by omega) (by omega)).1

namespace Record
variable (r : Record)

def contains := decide (r.box.Inside r.prev)
def component := along r.c.drift r.face

theorem unique (B : Panel) (h : Hull r.c.word r.c.obs r.c.lag B) (z : Cell) :
    B.Inside z ↔ r.box.Inside z :=
  ⟨h.minimal _ (panel_closed _) r.tight.cover z,
    r.tight.minimal _ (panel_closed _) h.cover z⟩

theorem exact (S : Nat) : (∃ p d, Good r.c.word S p d) ↔ r.c.atBox ≤ S :=
  r.proof.any_rectangle S

theorem exterior (off : r.contains = false) : r.c.boxes < r.c.cap := by
  have earlier := r.proof.boundary.ordered
  have clock : r.c.obs-1+1 = r.c.obs := by omega
  obtain ⟨f,h,eq⟩ := r.proof.runs
  have cut : ¬ r.box.Inside (orbit r.c.word (r.c.obs-1)).cell := by
    rw [r.previous]
    exact of_decide_eq_false off
  have count := exterior_bound r.proof.positive (d := r.c.drift)
    (by rw [clock]; exact r.proof.events) (by rw [clock]; exact r.tight.cover) cut
    f (by rw [clock]; exact h)
  unfold Claim.cap
  omega

theorem necessary (immediate : r.c.delay = 0) :
    r.contains = false ∧ 0 < r.component ∧ r.c.boxes < r.c.cap := by
  let c := r.c
  have earlier := r.proof.boundary.ordered
  have clock : r.c.obs-1+1 = r.c.obs := by omega
  have onset : ¬ Translation.Events c.word c.drift c.lag (r.c.obs-1) :=
    fun y => (Nat.not_le_of_lt (by omega : r.c.obs-1 < r.c.obs))
      (((r.proof.boundary.onsets r.proof.events).2.2 _).mp y)
  have hit : Good c.word (r.c.obs-1+1) c.lag c.drift := by
    rw [clock]
    exact (r.proof.rectangle _).mpr (by unfold Claim.atBox;rw [immediate];omega)
  obtain ⟨W,w⟩ := hit
  refine ⟨?_,?_,?_⟩
  · apply decide_eq_false
    intro mem
    apply outside w onset
    rw [r.previous]
    apply r.tight.minimal _ (panel_closed W) _ _ mem
    intro i hi
    simpa only [clock] using w.inside i hi
  · have u := forward w onset
    rw [clock] at u
    change 0 < along r.c.drift (orbit r.c.word r.c.obs).heading at u
    rwa [r.heading] at u
  · obtain ⟨f,h,eq⟩ := r.proof.runs
    have count := immediate_bound w onset f (by rw [clock]; exact h)
    change 1+changes f (r.c.lag-1) ≤ 2*(r.c.drift.1.natAbs+r.c.drift.2.natAbs) at count
    unfold Claim.cap
    omega

end Record
end AtlasFrontier.Short62
