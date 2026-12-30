import Short62.Spectrum

/-! A period of aligned readings suffices to compare two translating
tails with opposite drift. Compare two certified replays and propagate
their relation indefinitely. -/
namespace AtlasFrontier.Short30
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier
open TurmiteInterop.Replay LastFailure
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option Elab.async false
attribute [local irreducible] orbit

def opposite : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

/-- A half-turn about the point c/2 preserves the symbol seen. -/
def half (c : Cell) (r : Reading) : Reading :=
  ⟨(c.1-r.cell.1,c.2-r.cell.2),opposite r.heading,r.symbol⟩

variable {w v : Word} {t u p : Nat} {c d : Cell}

/-- Both orbits start from blank. Their rules may use different alphabets. -/
theorem extend_half (hp : 0 < p)
    (a : Translation.Events w d p t)
    (b : Translation.Events v (-d.1,-d.2) p u)
    (base : ∀ i, i < p → (orbit v (u+i)).observe = half c (orbit w (t+i)).observe)
    (i : Nat) : (orbit v (u+i)).observe = half c (orbit w (t+i)).observe := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lo : i < p
    · exact base i lo
    have prev := ih (i-p) (by omega)
    rw [show u+i=u+(i-p)+p by omega,show t+i=t+(i-p)+p by omega,
      b _ (by omega),a _ (by omega),prev]
    simp [translate,half,shift,Prod.ext_iff]
    omega

private def heading : TurmiteInterop.Side → Side
  | .north => .north
  | .east => .east
  | .south => .south
  | .west => .west

def seen (f : Frame) (s : Snapshot) : Reading :=
  ⟨s.cell,heading s.heading,(f.decode s).read⟩

theorem reading_at {a : Zone} {f : Frame} {x : Snapshot}
    (seg : f.Segment (ant a) initial x t) :
    (orbit a.word t).observe = seen f x := by
  obtain ⟨pos,dir,sym⟩ := Comparison.state_at seg
  have back : ∀ h, heading (PowerTransfer.side h) = h := by intro h; cases h <;> rfl
  unfold State.observe State.read seen
  rw [pos,sym,← dir,back]
  rfl

def checkHalf (a b : Zone) (f g : Frame) (x y : Snapshot)
    (s p : Nat) (c : Cell) : Bool :=
  (List.range p).all fun i =>
    match f.run (ant a) (s+i) x, g.run (ant b) i y with
    | some j, some k => decide (seen g k = half c (seen f j))
    | _, _ => false

theorem checkHalf_sound {a b : Zone} {f g : Frame} {x y : Snapshot} {s : Nat}
    (first : f.Segment (ant a) initial x t) (second : g.Segment (ant b) initial y u)
    (ok : checkHalf a b f g x y s p c = true) (i : Nat) (hi : i < p) :
    (orbit b.word (u+i)).observe = half c (orbit a.word (t+s+i)).observe := by
  have test := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  cases l : f.run (ant a) (s+i) x <;> cases r : g.run (ant b) i y <;>
    simp [l,r] at test
  rw [Nat.add_assoc,reading_at (first.append (Frame.run_sound l)),
    reading_at (second.append (Frame.run_sound r))]
  exact test

def discrepancy (w : Word) (d : Cell) (p t : Nat) (z : Cell) :=
  (orbit w (t+p)).symbols (shift d 1 z) ≠ (orbit w t).symbols z

theorem contents {B : Panel} {D : List Cell} {z : Cell}
    (ev : Translation.Events w d p u) (inv : Inventory w u p d B D)
    (swept : Rectangle.Sweep B d z) (ht : u ≤ t) :
    discrepancy w d p t z ↔ z ∈ D := by
  rw [inv z swept]
  exact ⟨fun h eq => h (Rectangle.agreement (z := z) ev eq t ht),
    fun h => conflict_persists ev h ht⟩

theorem missed {z : Cell} (ev : Translation.Events w d p u) (ht : u ≤ t)
    (bad : discrepancy w d p t z) : (orbit w t).cell ≠ z := by
  have e := ev t ht
  have eq : (orbit w (t+p)).cell = shift d 1 (orbit w t).cell := congrArg Reading.cell e
  intro hit
  unfold discrepancy at bad
  rw [← hit,← eq] at bad
  exact bad (congrArg Reading.symbol e)

end AtlasFrontier.Short30
