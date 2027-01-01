import GainSixtyFour.Wraps
import GainSeventyTwo.Flux

/-! Recover the least possible edge counts from the phase data. Starting
at the forbidden west or north boundary, the next edge residue is the
site residue minus the preceding edge residue, modulo seven. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop Itinerary GainTwentyFour GainTwentyFour.Columns
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
attribute [local irreducible] walk

/-- Packed 7 by 5 tables in the same order as Columns.digit. -/
def read3 (data : Nat) (z : Cell) :=
  let i := (z.1+175).toNat + 7 * (z.2-90).toNat
  (data >>> (3*i)) % 8

def offset := read3 0x1240024440006440
def required (z : Cell) := (digit z + 7 - offset z) % 7
def edge (row : Bool) : Side := if row then .west else .north
def prev (row : Bool) (z : Cell) := neighbour z (edge row)

def incoming (row : Bool) := read3 (if row then 0x10200499204aa9235b190466c8 else 0x912034d9220929366a98)
def outgoing (row : Bool) (z : Cell) := (required z + 7 - incoming row z) % 7
def minimum (z : Cell) :=
  max (incoming true z + outgoing true z) (incoming false z + outgoing false z)

def depth (z : Cell) := (z.1+175).toNat + (94-z.2).toNat
def consistent (row : Bool) (z : Cell) : Bool :=
  let p := prev row z
  decide (incoming row z < 7) &&
    if p ∈ sample then decide (depth p < depth z ∧ incoming row z = outgoing row p)
    else decide (allow p = false ∧ incoming row z = 0)

theorem tables : (sample.all fun z => consistent true z && consistent false z) = true ∧
    (sample.map required).sum = 78 ∧ (sample.map minimum).sum = 155 ∧
    (sample.all fun z => decide (0 < minimum z)) = true := by decide +kernel

variable {s : State} {n : Nat}

abbrev usage (s : State) (n : Nat) (z : Cell) (d : Side) := Flux.use w s z d n
abbrev total (s : State) (n : Nat) (z : Cell) := rank (pos w s) z n

private theorem linked (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (row : Bool) {z : Cell} (mem : z ∈ sample) :
    usage s n z (edge row) = usage s n (prev row z) (Flux.opposite (edge row)) := by
  have h := (sampled z).mp mem
  unfold region at h
  apply Flux.same <;> first | rw [start] | rw [stop]
  all_goals cases row <;> simp [ne_eq,Prod.ext_iff,edge,neighbour] <;> omega

private theorem incident (s : State) (n : Nat) (z : Cell) (row : Bool) :
    usage s n z (edge row) + usage s n z (Flux.opposite (edge row)) = total s n z := by
  cases row
  · exact (Flux.axes w s z n).2
  · exact (Flux.axes w s z n).1

private theorem transfer {a b c : Nat} (sum : a+b=c) :
    b%7 = (c%7+7-a%7)%7 := by omega

/-- All incoming and outgoing edge residues are forced throughout
the sample. Each axis starts at a guard-forbidden neighbour. -/
theorem edge_counts (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (guard : Permitted s n) (digits : ∀ z ∈ sample, total s n z % 7 = required z)
    (row : Bool) {z : Cell} (mem : z ∈ sample) :
    usage s n z (edge row) % 7 = incoming row z ∧
    usage s n z (Flux.opposite (edge row)) % 7 = outgoing row z := by
  suffices aux : ∀ k : Nat, ∀ a ∈ sample, depth a < k →
      usage s n a (edge row) % 7 = incoming row a ∧
      usage s n a (Flux.opposite (edge row)) % 7 = outgoing row a from
    aux (depth z+1) z mem (by omega)
  intro k
  induction k with
  | zero => intro a mem lt; omega
  | succ k ih =>
    intro a ha small
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tables.1 a ha)
    have good : consistent row a = true := by cases row;exact ok.2;exact ok.1
    simp only [consistent,Bool.and_eq_true,decide_eq_true_eq] at good
    have first : usage s n a (edge row) % 7 = incoming row a := by
      rw [linked start stop row ha]
      split at good
      next hp =>
        have h := of_decide_eq_true good.2
        exact (ih _ hp (by omega)).2.trans h.2.symm
      next =>
        have h := of_decide_eq_true good.2
        have zero : total s n (prev row a) = 0 := by
          apply GainSixtyFour.zero_rank
          intro i hi eq
          have yes := guard i hi
          rw [eq,h.1] at yes
          contradiction
        have eq := incident s n (prev row a) row
        omega
    refine ⟨first,?_⟩
    rw [transfer (incident s n a row),first,digits _ ha,outgoing]

theorem basic (start : s.cell = (2,-18)) (stop : (walk w s n).cell = (-169,100))
    (guard : Permitted s n) (digits : ∀ z ∈ sample, total s n z % 7 = required z)
    {z : Cell} (mem : z ∈ sample) : minimum z ≤ total s n z := by
  have lower (r : Bool) : incoming r z + outgoing r z ≤ total s n z := by
    obtain ⟨a,b⟩ := edge_counts start stop guard digits r mem
    rw [← a,← b,← incident s n z r]
    exact Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)
  exact Nat.max_le.mpr ⟨lower true,lower false⟩

end AtlasFrontier.GainSeventyTwo
