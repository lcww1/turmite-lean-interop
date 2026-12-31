module

/-! Four independent choices among six symbols, numbered explicitly. -/
@[expose] public section
namespace AtlasFrontier.Short508.Alphabet
set_option autoImplicit false

abbrev Packet := Fin 6 × Fin 6 × Fin 6 × Fin 6

def symbol (i : Fin 6) := if i.val = 0 then 0 else 10+i.val

def digit (a : Nat) : Fin 6 := ⟨(a-10)%6,by omega⟩

def permitted (a : Nat) := a = 0 ∨ (11 ≤ a ∧ a < 16)

instance (a : Nat) : Decidable (permitted a) := by unfold permitted; infer_instance

theorem valid (i : Fin 6) : permitted (symbol i) := by unfold permitted symbol; split <;> omega

theorem read_write (i : Fin 6) : digit (symbol i) = i := by
  apply Fin.ext
  simp only [digit,symbol]
  split <;> omega

theorem write_read {a : Nat} (ok : permitted a) : symbol (digit a) = a := by
  have test : ∀ n : Fin 16, permitted n.val → symbol (digit n.val) = n.val := by decide
  exact test ⟨a,by unfold permitted at ok;omega⟩ ok

def number (x : Packet) : Fin 1296 :=
  ⟨x.1.val + 6*x.2.1.val + 36*x.2.2.1.val + 216*x.2.2.2.val,by omega⟩

def packet (n : Fin 1296) : Packet :=
  (⟨n.val%6,by omega⟩,⟨n.val/6%6,by omega⟩,⟨n.val/36%6,by omega⟩,⟨n.val/216,by omega⟩)

theorem packet_number (x : Packet) : packet (number x) = x := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [packet,number,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem number_packet (n : Fin 1296) : number (packet n) = n := by
  apply Fin.ext
  simp only [packet,number]
  omega

theorem count :
    (∀ a b, number a = number b → a = b) ∧ ∀ n, ∃ a, number a = n := by
  constructor
  · intro a b eq
    rw [← packet_number a,← packet_number b,eq]
  exact fun n => ⟨packet n,number_packet n⟩

end AtlasFrontier.Short508.Alphabet
