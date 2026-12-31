import GainThirtyTwo.Projection
import GainSixteen.Entrance

/-! On the existing 416×400 three-bit frame, three tile values suffice.
Any complete certificate using whole tiles of this grid must inspect
those three, provided it works for all valid tapes with the guard and pose.
This lower bound does not assume that such tapes occur from blank. -/
namespace AtlasFrontier.GainThirtyTwo.Projection
open TurmiteInterop TurmiteInterop.SparseReplay GainTwentyFour GainTwentyFour.Columns
open GainSixteen (destination)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
attribute [local irreducible] walk

def keys : List Nat := [469,470,496]

theorem layout :
    (tests.all fun z => decide (destination.Inside z ∧ tile destination z ∈ keys)) = true ∧
    (keys.all fun i => decide (i ∈ tests.map (tile destination))) = true := by decide +kernel

private theorem located {z : Cell} (mem : z ∈ tests) :
    destination.Inside z ∧ tile destination z ∈ keys :=
  of_decide_eq_true (List.all_eq_true.mp layout.1 z mem)

/-- The low 768 bits of each field store a 16×16 tile. -/
structure Three where
  sampleTile : Nat
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

def extract (b : Board) : Three := ⟨b.lookup 469,b.lookup 470,b.lookup 496⟩

def Three.phase (p : Three) (z : Cell) : Nat :=
  let k := tile destination z
  destination.digit (if k = 469 then p.sampleTile else if k = 470 then p.lower else p.upper)
    (slot destination z)

def Three.word (p : Three) : Nat := pack p.phase tests

theorem phases (b : Board) {z : Cell} (mem : z ∈ tests) :
    (extract b).phase z = read destination b z := by
  obtain ⟨inside,k⟩ := located mem
  rw [SparseReplay.read,ite_eq_left inside]
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with h|h|h <;> simp [extract,Three.phase,h]

theorem pack_eq {f g : Cell → Nat} {xs : List Cell} (eq : ∀ z ∈ xs, f z = g z) :
    pack f xs = pack g xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.forall_mem_cons] at eq
    rw [pack,pack,eq.1,ih eq.2]

theorem extract_word (a : Snapshot) :
    (extract a.board).word = stamp (decode destination a) :=
  pack_eq (fun _ h => phases _ h)

def check (a : Snapshot) : Bool :=
  decide (Probe.pose (decode destination a) = top) && acceptsWord (extract a.board).word

/-- Compare the projected-state implementation with the direct 37 tests.
No validity hypothesis or support check is needed for this equality. -/
theorem check_iff (a : Snapshot) : check a = true ↔ accepts destination a = true := by
  have fit (z : Cell) : (decode destination a).symbols z < 8 := by
    change read destination a.board z < 8
    rw [SparseReplay.read]
    split
    · exact Nat.mod_lt _ (by decide)
    decide
  rw [check,extract_word,Bool.and_eq_true,decide_eq_true_eq,accepted_iff fit,tested]

def CertifiesTiles (s : State) (js : List Nat) :=
  ∀ u, Valid w u → Early u →
    (∀ z, destination.Inside z → tile destination z ∈ js → u.symbols z = s.symbols z) →
      Target (walk w u 62)

theorem necessary_and_sufficient {s : State} (c : Candidate s) (js : List Nat) :
    CertifiesTiles s js ↔ keys ⊆ js := by
  constructor
  · intro cert j mem
    have key : j ∈ tests.map (tile destination) :=
      of_decide_eq_true (List.all_eq_true.mp layout.2 j mem)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp key
    apply Classical.byContradiction
    intro miss
    obtain ⟨u,v,early,_,off,no⟩ := c.essential hz
    apply no
    apply cert u v early
    intro y _ hy
    exact off y (fun eq => miss (eq ▸ hy))
  intro cover u v early same
  apply (c.certifies_iff tests).mpr (fun _ h => h) u v early
  intro z hz
  exact same z (located hz).1 (cover (located hz).2)

end AtlasFrontier.GainThirtyTwo.Projection
