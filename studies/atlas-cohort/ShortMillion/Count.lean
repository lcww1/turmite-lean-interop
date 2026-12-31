import ShortMillion.Frequencies

/-! Exactly how many independent phase vectors the table admits.
The separate profile proof identifies this table with the actual walk. -/
namespace AtlasFrontier.ShortMillion.Profile
open TurmiteInterop Short700 Short700.Packets
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def total : Nat := 9^25 * 7^37 * 6^20 * 5^33 * 4^8 * 3^28

theorem digits : 10^111 ≤ total ∧ total < 10^112 := by decide +kernel

theorem shape : table.length = 920 ∧ ordered table = true ∧
    (table.all fun x => decide (0 < x.2)) = true := by decide +kernel

/-- Numbers of classes visited once, twice, …, six times, then seven or more. -/
theorem bins :
    ((List.range 6).map fun n => table.countP (fun x => x.2 == n+1)) =
      [25,37,20,33,8,28] ∧
    table.countP (fun x => 7 ≤ x.2) = 769 := by decide +kernel

def phases : Nat → List Nat
  | 0 => List.range 16
  | 1 => [0,1,2,3,4,5,8,14,15]
  | 2 => [0,1,2,3,4,14,15]
  | 3 => [0,1,2,3,14,15]
  | 4 => [0,1,2,14,15]
  | 5 => [0,1,14,15]
  | 6 => [0,14,15]
  | _ => [0]

theorem choices (x : Row) (h : x ∈ table) :
    options word x = phases x.2 := by
  have bounds : (table.all fun y => decide (y.2 < 44)) = true := by decide +kernel
  have finite : ∀ i : Fin 44, Short19.phases word i.val 0 = phases i.val :=
    by decide +kernel
  exact finite ⟨x.2,of_decide_eq_true (List.all_eq_true.mp bounds x h)⟩

theorem freedom : table.countP (fun x => 1 < (phases x.2).length) = 151 ∧
    table.countP (fun x => phases x.2 == [0]) = 769 := by decide +kernel

theorem representative {x : Row} (h : x ∈ table) : 0 ≤ x.1.1 ∧ x.1.1 < 42 := by
  have ok : (table.all fun y => decide (0 ≤ y.1.1 ∧ y.1.1 < 42)) = true :=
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

end AtlasFrontier.ShortMillion.Profile
