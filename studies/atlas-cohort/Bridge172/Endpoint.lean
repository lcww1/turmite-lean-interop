import Mega48Handoff

/-! A terminal certificate can accept the state equality alone. The decoded
frame fixes every symbol outside the frame to zero, whether or not those
sites were visited. This is different from asserting a bound on past writes. -/
namespace AtlasFrontier.Handoff
open TurmiteInterop TurmiteInterop.SparseReplay
open TurmiteLean.Highways.Frontier
set_option autoImplicit false

/-- Carry a checkpoint equality through a certified sparse segment. -/
theorem reach {w : Word} {T n : Nat} {f : Replay.Frame} {a b : Snapshot}
    (pre : walk w blank T = decode f a) (chunk : Segment f w a b n) :
    walk w blank (T+n) = decode f b := by
  have eq (k : Nat) : walk w blank (T+k) = walk w (decode f a) k := by
    induction k with
    | zero => exact pre
    | succ _ ih => exact congrArg (step w) ih
  exact (eq n).trans chunk.destination

/-- A full endpoint equality and the finite comparisons suffice for entry.
The endpoint may have been reached from an arbitrary initial state. -/
theorem entry_of_decoded {r : Record} {w : Window} {f : Replay.Frame} {a : Snapshot}
    {s : TurmiteLean.Highways.State} (eq : PowerTransfer.state s = decode f a)
    (fits : coversFrame w f) (done : w.finished r.band = true)
    (pass : test r w f a = true) : r.band.Entry r.start s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  refine ⟨?_,?_,fun z scope => ?_⟩
  · rw [shift_zero]
    exact (congrArg State.cell eq).trans pass.1.1
  · change s.heading = r.start.face
    have he := (congrArg State.heading eq).trans pass.1.2
    change PowerTransfer.side _ = PowerTransfer.side _ at he
    cases h : s.heading <;>
      cases h' : r.start.face <;> first | rfl | (rw [h,h'] at he; contradiction)
  · rw [shift_zero]
    have readEq : s.symbols z =
        read f a.board z := congrArg (fun s : State => s.symbols z) eq
    rw [readEq]
    rcases Window.cover done scope with mem | gone
    · exact pass.2 z mem
    have off : ¬ f.Inside z := by
      have past := gone.2
      unfold Zone.Past Window.region at past
      simp only at past
      unfold coversFrame at fits
      unfold Replay.Frame.Inside
      omega
    simp [SparseReplay.read,off,Zone.expand,r.band.absent r.start gone.1]

/-- The proof that reaches this endpoint from blank need not expose
the sequence of frames used for earlier writes. -/
theorem hit_of_endpoint {r : Record} {w : Window} {f : Replay.Frame} {a : Snapshot}
    (eq : walk (ant r.band) blank r.clock = decode f a)
    (fits : coversFrame w f) (done : w.finished r.band = true)
    (pass : test r w f a = true) : r.Hit := by
  have physical : walk (ant r.band) blank r.clock =
      PowerTransfer.state (TurmiteLean.Highways.orbit r.band.word r.clock) := by
    rw [← TurmiteLean.Highways.Memory.walk_blank]
    exact PowerTransfer.walk_eq r.band.word TurmiteLean.Highways.blank r.clock
  rw [physical] at eq
  exact entry_of_decoded (r := r) eq fits done pass

/-- A successful finite test at the end of any certified sparse segment
classifies the seeded path from its own origin, provided the seed is valid. -/
theorem classify_seed {r : Record} {w : Window} {f : Replay.Frame} {a b : Snapshot} {n : Nat}
    (segment : Segment f (ant r.band) a b n) (ok : Valid (ant r.band) (decode f a))
    (fits : coversFrame w f) (done : w.finished r.band = true)
    (pass : test r w f b = true) :
    Classified r.band (decode f a) n r.period r.minimum r.flex := by
  obtain ⟨s,same⟩ : ∃ s, PowerTransfer.state s = decode f a := by
    rcases a with ⟨cell,face,board⟩
    cases face
    · exact ⟨⟨cell,.north,read f board⟩,rfl⟩
    · exact ⟨⟨cell,.east,read f board⟩,rfl⟩
    · exact ⟨⟨cell,.south,read f board⟩,rfl⟩
    · exact ⟨⟨cell,.west,read f board⟩,rfl⟩
  have eq (i : Nat) : PowerTransfer.state (runFrom r.band.word s i) =
      walk (ant r.band) (PowerTransfer.state s) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (PowerTransfer.step_eq r.band.word (runFrom r.band.word s i)).symm.trans
        (congrArg (step (ant r.band)) ih)
  rw [← same]
  apply r.proof.classify
  · rwa [same]
  · rw [same]
    let panel : Panel := ⟨f.west,f.south,f.width,f.height⟩
    refine ⟨panel.cells,fun z away => ?_⟩
    have off : ¬f.Inside z := fun mem => away (panel.covers mem)
    simp [SparseReplay.decode,SparseReplay.read,off]
  · apply entry_of_decoded (r := r) _ fits done pass
    rw [eq,same]
    exact segment.destination

end AtlasFrontier.Handoff
