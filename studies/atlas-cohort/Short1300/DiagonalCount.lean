import Short1300.DiagonalTable

/-! Exactly how many independent phase vectors the table admits.
The separate profile proof identifies this table with the actual walk. -/
namespace AtlasFrontier.Short1300.Diagonal
open TurmiteInterop Short700 Short700.Packets
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def total : Nat := 7^27 * 6^27 * 5^57 * 4^63 * 3^15

theorem digits : 10^128 ≤ total ∧ total < 10^129 := by decide +kernel

theorem shape : table.length = 1257 ∧ ordered table = true ∧
    (table.all fun x => decide (0 < x.2)) = true := by decide +kernel

/-- Class counts for 1 through 5 visits, then 6 or more. -/
theorem bins :
    ((List.range 5).map fun n => table.countP (fun x => x.2 == n+1)) =
      [27,27,57,63,15] ∧
    table.countP (fun x => 6 ≤ x.2) = 1068 := by decide +kernel

def phases : Nat → List Nat
  | 0 => List.range 14
  | 1 => [0,1,2,3,4,12,13]
  | 2 => [0,1,2,3,12,13]
  | 3 => [0,1,2,12,13]
  | 4 => [0,1,12,13]
  | 5 => [0,12,13]
  | _ => [0]

theorem bound (x : Row) (h : x ∈ table) : x.2 < 54 := by
  have ok : (table.all fun y => decide (y.2 < 54)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok x h)

theorem choices (x : Row) (h : x ∈ table) :
    options word x = phases x.2 := by
  have finite : ∀ i : Fin 54, Short19.phases word i.val 0 = phases i.val :=
    by decide +kernel
  exact finite ⟨x.2,bound x h⟩

theorem threshold (x : Row) (h : x ∈ table) :
    (∀ a ∈ options word x, a = 0) ↔ 6 ≤ x.2 := by
  rw [choices x h]
  have finite : ∀ i : Fin 54, ((phases i.val).all fun a => a == 0) = true ↔ 6 ≤ i.val :=
    by decide +kernel
  simpa [List.all_eq_true] using finite ⟨x.2,bound x h⟩

theorem freedom : table.countP (fun x => 1 < (phases x.2).length) = 189 ∧
    table.countP (fun x => phases x.2 == [0]) = 1068 := by decide +kernel

theorem representative {x : Row} (h : x ∈ table) : 0 ≤ x.1.1 ∧ x.1.1 < 60 := by
  have ok : (table.all fun y => decide (0 ≤ y.1.1 ∧ y.1.1 < 60)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok x h)

theorem count :
    (Packets.alphabet word table).Nodup ∧
    (Packets.alphabet word table).length = total := by
  refine ⟨nodup _ _,?_⟩
  have mult (x) (h : x ∈ table) : (options word x).length = (phases x.2).length :=
    congrArg List.length (choices x h)
  rw [Packets.length,size,List.map_congr_left mult]
  decide +kernel

end AtlasFrontier.Short1300.Diagonal
