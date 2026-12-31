import Short1300.ObliqueTable

/-! Exactly how many independent phase vectors the table admits.
The separate profile proof identifies this table with the actual walk. -/
namespace AtlasFrontier.Short1300.Oblique
open TurmiteInterop Short700 Short700.Packets
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def total : Nat := 5^376 * 4^492 * 3^476 * 2^1249

theorem digits : 10^1162 ≤ total ∧ total < 10^1163 := by decide +kernel

theorem shape : table.length = 3890 ∧ ordered table = true ∧
    (table.all fun x => decide (0 < x.2)) = true := by decide +kernel

/-- Class counts for 1 through 8 visits, then 9 or more. -/
theorem bins :
    ((List.range 8).map fun n => table.countP (fun x => x.2 == n+1)) =
      [239,137,166,326,267,209,560,689] ∧
    table.countP (fun x => 9 ≤ x.2) = 1297 := by decide +kernel

def phases : Nat → List Nat
  | 0 => List.range 16
  | 1 => [0,2,4,6,14]
  | 2 => [0,2,4,6,14]
  | 3 => [0,2,4,14]
  | 4 => [0,2,4,14]
  | 5 => [0,2,14]
  | 6 => [0,2,14]
  | 7 => [0,14]
  | 8 => [0,14]
  | _ => [0]

theorem bound (x : Row) (h : x ∈ table) : x.2 < 18 := by
  have ok : (table.all fun y => decide (y.2 < 18)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok x h)

theorem choices (x : Row) (h : x ∈ table) :
    options word x = phases x.2 := by
  have finite : ∀ i : Fin 18, Short19.phases word i.val 0 = phases i.val :=
    by decide +kernel
  exact finite ⟨x.2,bound x h⟩

theorem threshold (x : Row) (h : x ∈ table) :
    (∀ a ∈ options word x, a = 0) ↔ 9 ≤ x.2 := by
  rw [choices x h]
  have finite : ∀ i : Fin 18, ((phases i.val).all fun a => a == 0) = true ↔ 9 ≤ i.val :=
    by decide +kernel
  simpa [List.all_eq_true] using finite ⟨x.2,bound x h⟩

theorem freedom : table.countP (fun x => 1 < (phases x.2).length) = 2593 ∧
    table.countP (fun x => phases x.2 == [0]) = 1297 := by decide +kernel

theorem representative {x : Row} (h : x ∈ table) : 0 ≤ x.1.1 ∧ x.1.1 < 24 := by
  have ok : (table.all fun y => decide (0 ≤ y.1.1 ∧ y.1.1 < 24)) = true :=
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

end AtlasFrontier.Short1300.Oblique
