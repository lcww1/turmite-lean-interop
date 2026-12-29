import TurmiteInterop.SparseReplay

/-! Exact sparse snapshots for arbitrary rectangular frames.
The pose fields are copied independently and may be outside the frame.
No tile-alignment or previous-path hypothesis is required. -/

namespace AtlasFrontier.Balance

open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false

variable (f : Replay.Frame) (s : State)

private def cells : List Cell :=
  (List.range f.height).flatMap fun (j : Nat) =>
    (List.range f.width).map fun (i : Nat) => (f.west+i,f.south+j)

private theorem covers (z : Cell) : z ∈ cells f ↔ f.Inside z := by
  unfold cells Replay.Frame.Inside
  simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,i,hi,rfl⟩
    simp only
    omega
  · intro h
    exact ⟨(z.2-f.south).toNat,by omega,(z.1-f.west).toNat,by omega,
      by ext <;> simp <;> omega⟩

private def pack (xs : List Cell) : Board :=
  xs.foldr (fun z b => put f b z (s.symbols z)) .empty

/-- A direct encoder, including partial edge tiles. It copies no cells
outside the frame and stores no blank subtrees. -/
def encode : Snapshot := ⟨s.cell,s.heading,pack f s (cells f)⟩

theorem pruned : (encode f s).board.Pruned := by
  suffices h : ∀ xs, (pack f s xs).Pruned from h _
  intro xs
  induction xs with
  | nil => trivial
  | cons z xs ih => exact Board.write_pruned ih _ _

/-- The cells that matter are exactly the ones with nonzero phase.
The bound also handles frames with zero bits or zero area. -/
def Fits : Prop :=
  (∀ z, s.symbols z ≠ 0 → f.Inside z) ∧ (∀ z, s.symbols z < 2^f.bits)

private theorem read_pack (xs : List Cell) (z : Cell)
    (inside : ∀ x ∈ xs, f.Inside x) (small : ∀ x, s.symbols x < 2^f.bits) :
    SparseReplay.read f (pack f s xs) z = if z ∈ xs then s.symbols z else 0 := by
  induction xs with
  | nil => simp [pack,SparseReplay.read,Replay.Frame.digit]
  | cons x xs ih =>
    change SparseReplay.read f (put f (pack f s xs) x (s.symbols x)) z = _
    rw [read_put _ _ _ _ _ (inside _ (by simp)) (small x),
        ih (fun x hx => inside _ (List.mem_cons_of_mem _ hx))]
    by_cases h : z = x <;> simp [h]

theorem decode_encode (h : Fits f s) : SparseReplay.decode f (encode f s) = s := by
  have eq : SparseReplay.read f (pack f s (cells f)) = s.symbols := by
    funext z
    rw [read_pack _ _ _ _ (fun x => (covers f x).mp) h.2]
    by_cases nz : s.symbols z = 0
    · simp [nz]
    · exact ite_eq_left ((covers f z).mpr (h.1 z nz))
  simp only [SparseReplay.decode,encode,eq]

theorem fits_decode (a : Snapshot) : Fits f (SparseReplay.decode f a) := by
  constructor
  · intro z nz
    by_cases h : f.Inside z
    · exact h
    · exact False.elim (nz (by simp [SparseReplay.decode,SparseReplay.read,h]))
  · intro z
    have pos : 0 < 2^f.bits := Nat.two_pow_pos _
    by_cases h : f.Inside z
    · simp only [SparseReplay.decode,SparseReplay.read,h,ite_true,Replay.Frame.digit]
      exact Nat.mod_lt _ pos
    · simpa [SparseReplay.decode,SparseReplay.read,h] using pos

theorem encodable_iff : (∃ a : Snapshot, s = SparseReplay.decode f a) ↔ Fits f s := by
  constructor
  · rintro ⟨a,rfl⟩
    exact fits_decode f a
  · intro h
    exact ⟨_,(decode_encode f s h).symm⟩

/-- A single sufficiently large phase witnesses the least possible bit width. -/
theorem bit_width {k : Nat} {z : Cell}
    (high : 2^k ≤ s.symbols z) (small : ∀ x, s.symbols x < 2^(k+1)) :
    (∀ x, s.symbols x < 2^f.bits) ↔ k+1 ≤ f.bits := by
  constructor
  · intro fits
    have h : 2^k < 2^f.bits := Nat.lt_of_le_of_lt high (fits z)
    by_cases gt : k < f.bits
    · exact gt
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show f.bits ≤ k by omega)
      omega
  · exact fun le x => Nat.lt_of_lt_of_le (small x) (Nat.pow_le_pow_right (by decide) le)

end AtlasFrontier.Balance
