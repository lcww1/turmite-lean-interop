import Frontier.Replay
import Frontier.Record

/-! A verified prefix can be used with a larger write bound for the rest of
the orbit. Only the remaining moves and finite endpoint reads are needed. -/
namespace AtlasFrontier
open TurmiteInterop TurmiteInterop.Replay
set_option autoImplicit false

def coversFrame (w : Window) (f : Frame) : Prop :=
  w.box.west ≤ f.west ∧ f.west+f.width ≤ w.box.west+w.box.width ∧
  w.box.south ≤ f.south ∧ f.south+f.height ≤ w.box.south+w.box.height

instance (w : Window) (f : Frame) : Decidable (coversFrame w f) := by
  unfold coversFrame
  infer_instance

def Remaining (r : Record) (w : Window) (s : State) (n : Nat) : Prop :=
  let final := walk (ant r.band) s n
  (∀ i, i < n → w.box.Inside (pos (ant r.band) s i)) ∧
  final.cell = r.start.cell ∧ final.heading = PowerTransfer.side r.start.face ∧
  ∀ z ∈ w.targets r.band, final.symbols z = (r.band.expand r.start).symbols z

/-- The clock in the record counts all physical moves. The remaining
obligation starts at the saved state and uses the difference of clocks. -/
theorem resume_from {r : Record} {w : Window} {f : Frame} {s : State} {k : Nat}
    (earlier : ∀ i, i < k → f.Inside (pos (ant r.band) blank i))
    (resume : ∀ t, walk (ant r.band) blank (k+t) = walk (ant r.band) s t)
    (fits : coversFrame w f) (le : k ≤ r.clock) (done : w.finished r.band = true)
    (rest : Remaining r w s (r.clock-k)) : r.Hit := by
  have physical (t : Nat) :
      walk (ant r.band) blank t =
        PowerTransfer.state (TurmiteLean.Highways.orbit r.band.word t) := by
    rw [← TurmiteLean.Highways.Memory.walk_blank]
    exact PowerTransfer.walk_eq r.band.word TurmiteLean.Highways.blank t
  obtain ⟨bound,pose,face,reads⟩ := rest
  have bounds : w.bounded r.band r.clock := by
    intro i hi
    change w.box.Inside (PowerTransfer.state (TurmiteLean.Highways.orbit r.band.word i)).cell
    rw [← physical]
    by_cases lt : i < k
    · have inside := earlier i lt
      unfold Frame.Inside pos at inside
      unfold coversFrame at fits
      unfold TurmiteLean.Highways.Frontier.Panel.Inside
      omega
    · rw [show i = k+(i-k) by omega,resume]
      exact bound _ (by omega)
  have eq := resume (r.clock-k)
  rw [Nat.add_sub_of_le le,physical] at eq
  apply (Window.entry_iff done bounds).mpr
  refine ⟨(congrArg State.cell eq).trans pose,?_,fun z mem =>
    (congrArg (fun s : State => s.symbols z) eq).trans (reads z mem)⟩
  have he := (congrArg State.heading eq).trans face
  change PowerTransfer.side _ = PowerTransfer.side _ at he
  cases h : (TurmiteLean.Highways.orbit r.band.word r.clock).heading <;>
    cases h' : r.start.face <;> first | rfl | (rw [h,h'] at he; contradiction)

/-- The clock in the record counts all physical moves. The remaining
obligation starts at the saved state and uses the difference of clocks. -/
theorem resume_entry {r : Record} {w : Window} {f : Frame} {snap : Snapshot} {k : Nat}
    (early : f.Segment (ant r.band) initial snap k)
    (fits : coversFrame w f) (le : k ≤ r.clock) (done : w.finished r.band = true)
    (rest : Remaining r w (f.decode snap) (r.clock-k)) : r.Hit :=
  resume_from early.from_blank.2 early.resume fits le done rest

end AtlasFrontier
