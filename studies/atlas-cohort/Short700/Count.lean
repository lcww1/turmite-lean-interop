import Short700.Frequencies

/-! Exactly how many independent phase vectors the table admits.
The separate profile proof identifies this table with the actual walk. -/
namespace AtlasFrontier.Short700.Profile
open TurmiteInterop Packets
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def total : Nat := 6^231 * 5^129 * 4^456 * 3^379 * 2^842

theorem digits : 10^978 ≤ total ∧ total < 10^979 := by decide +kernel

theorem shape : table.length = 2936 ∧ ordered table = true ∧
    (table.all fun x => decide (0 < x.2)) = true := by decide +kernel

/-- Numbers of classes visited once, twice, …, eight times, then nine or more. -/
theorem bins :
    ((List.range 8).map fun n => table.countP (fun x => x.2 == n+1)) =
      [231,129,161,295,215,164,388,454] ∧
    table.countP (fun x => 9 ≤ x.2) = 899 := by decide +kernel

def phases : Nat → List Nat
  | 0 => List.range 16
  | 1 => [0,2,4,6,13,14]
  | 2 => [0,2,4,6,14]
  | 3 | 4 => [0,2,4,14]
  | 5 | 6 => [0,2,14]
  | 7 | 8 => [0,14]
  | _ => [0]

theorem choices (x : Row) (h : x ∈ table) :
    options word x = phases x.2 := by
  have bounds : (table.all fun y => decide (y.2 < 17)) = true := by decide +kernel
  have finite : ∀ i : Fin 17, Short19.phases word i.val 0 = phases i.val :=
    by decide +kernel
  exact finite ⟨x.2,of_decide_eq_true (List.all_eq_true.mp bounds x h)⟩

theorem freedom : table.countP (fun x => 1 < (phases x.2).length) = 2037 ∧
    table.countP (fun x => phases x.2 == [0]) = 899 := by decide +kernel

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

end AtlasFrontier.Short700.Profile
