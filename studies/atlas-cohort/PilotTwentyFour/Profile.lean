import PilotSixteen.Capacity
import PilotTwentyFour.Frames

/-! A first landing through any edge extends a sharp rectangular frame
bound. The argument accepts any word, starting frame and ordered sequence
of sides. The landing itself requires no write until the next move. -/
namespace AtlasFrontier.PilotTwentyFour
open TurmiteInterop
open PilotSixteen (Margins)
set_option autoImplicit false
set_option maxHeartbeats 12000000

def grow (f : Replay.Frame) (m : Margins) : Replay.Frame :=
  ⟨f.west - 16*m.west,f.south - 16*m.south,
   f.width + 16*(m.west+m.east),f.height + 16*(m.south+m.north),f.bits⟩

def Fits (w : Word) (f : Replay.Frame) (m : Margins) (t : Nat) :=
  ∀ i, i < t → (grow f m).Inside (pos w blank i)

def Sub (p m : Margins) :=
  p.west ≤ m.west ∧ p.east ≤ m.east ∧ p.south ≤ m.south ∧ p.north ≤ m.north

def noneYet (_ : Nat) : Margins := ⟨0,0,0,0⟩

def bump (m : Margins) : Side → Margins
  | .west => {m with west := m.west + 1}
  | .east => {m with east := m.east + 1}
  | .south => {m with south := m.south + 1}
  | .north => {m with north := m.north + 1}

/-- The old margins are still valid through time t. -/
def addExit (p : Nat → Margins) (t : Nat) (d : Side) (n : Nat) :=
  if n ≤ t then p n else bump (p t) d

def border (f : Replay.Frame) (z : Cell) : Side → Prop
  | .west => z.1 = f.west - 1
  | .east => z.1 = f.west + f.width
  | .south => z.2 = f.south - 1
  | .north => z.2 = f.south + f.height

/-- A sharp componentwise test over an entire interval of prefix lengths. -/
def Exact (w : Word) (f : Replay.Frame) (p : Nat → Margins) (b : Nat) :=
  ∀ n, n ≤ b → ∀ m, Fits w f m n ↔ Sub (p n) m

variable {w : Word} {f : Replay.Frame} {p : Nat → Margins} {a b : Nat}
    {m q : Margins} {d : Side}

theorem Fits.weaken (ok : Fits w f m b) (wide : Sub m q) (short : a ≤ b) :
    Fits w f q a := by
  intro i hi
  have h := ok i (by omega)
  unfold Sub at wide
  simp only [Replay.Frame.Inside,grow] at h ⊢
  omega

theorem base_exact (ok : Fits w f (noneYet 0) b) : Exact w f noneYet b := by
  intro n hi q
  exact ⟨fun _ => by simp [Sub,noneYet],fun h => ok.weaken h hi⟩

theorem bump_needed {z : Cell} (old : Sub m q) (cross : border (grow f m) z d)
    (covers : (grow f q).Inside z) : Sub (bump m d) q := by
  cases d <;> simp only [border,bump,Sub,Replay.Frame.Inside,grow] at * <;> omega

theorem Exact.advance (prev : Exact w f p a) (side : Side)
    (cross : border (grow f (p a)) (pos w blank a) side)
    (next : Fits w f (bump (p a) side) b) :
    Exact w f (addExit p a side) b := by
  intro n hi q
  unfold addExit
  by_cases h : n ≤ a
  · rw [ite_eq_left h]
    exact prev n h q
  · rw [ite_eq_right h]
    refine ⟨fun ok => ?_,fun hq => next.weaken hq hi⟩
    have old := (prev a (Nat.le_refl _) q).mp (fun i lt => ok i (by omega))
    exact bump_needed old cross (ok a (by omega))

theorem Exact.attain (h : Exact w f p b) (ha : a ≤ b) : Fits w f (p a) a :=
  (h _ ha _).mpr (by simp [Sub])

def allSides (k : Nat) : Margins := ⟨k,k,k,k⟩
def radius (m : Margins) := max (max m.west m.east) (max m.south m.north)

theorem Exact.symmetric (h : Exact w f p b) (ha : a ≤ b) (k : Nat) :
    Fits w f (allSides k) a ↔ radius (p a) ≤ k := by
  rw [h _ ha _]
  simp only [Sub,allSides,radius]
  omega

def area (f : Replay.Frame) := f.width / 16 * (f.height / 16)
def slots (f : Replay.Frame) (m : Margins) := area (grow f m)

theorem slots_mono (h : Sub m q) : slots f m ≤ slots f q := by
  unfold Sub at h
  simp only [slots,area,grow]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Any valid choice of margins costs at least the prescribed number
of tile slots. Each dimension is rounded down, exactly for tiled frames. -/
theorem Exact.minimum (h : Exact w f p b) (ha : a ≤ b) (valid : Fits w f m a) :
    slots f (p a) ≤ slots f m :=
  slots_mono ((h a ha m).mp valid)

theorem Exact.symmetric_minimum (h : Exact w f p b) (ha : a ≤ b) {k : Nat}
    (valid : Fits w f (allSides k) a) :
    slots f (allSides (radius (p a))) ≤ slots f (allSides k) := by
  have bound := (h.symmetric ha k).mp valid
  exact slots_mono (by simp [Sub,allSides,bound])

/-- A landing records the location and heading, with no assumption about
the symbol on that square. -/
structure Hit (w : Word) (n : Nat) (z : Cell) (d : Side) : Prop where
  cell : pos w blank n = z
  heading : dir w blank n = d

theorem Hit.edge {z : Cell} (h : Hit w a z d) (fix : border f z d) :
    border f (pos w blank a) d := by
  rw [h.cell]
  exact fix

open SparseReplay in
theorem hit_of {s : Snapshot} {z : Cell} (seg : Segment f w initial s b)
    (point : s.cell = z) (heading : s.heading = d) : Hit w b z d := by
  constructor
  · unfold pos
    rw [seg.from_blank.1]
    exact point
  · unfold dir
    rw [seg.from_blank.1]
    exact heading

end AtlasFrontier.PilotTwentyFour
