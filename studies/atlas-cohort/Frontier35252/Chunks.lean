import Frontier35252.Histogram
import Frontier876.Lines

/-! Count short blocks independently and add their packed histograms.
The final count theorem bounds the length of the entire list, so even
a carry hidden at a block boundary cannot pass the digit check. -/
namespace AtlasFrontier.Histogram
open TurmiteInterop TurmiteInterop.Itinerary TurmiteLean.Highways.Frontier
open Short.Through876 (lineKey)
set_option autoImplicit false

theorem pack_append (b : Nat) (xs ys : List Nat) :
    pack b (xs ++ ys) = pack b xs + pack b ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp only [List.cons_append,pack,ih,Nat.add_assoc]

def tally (t : Table) (xs : List Cell) (v : Nat) :=
  xs.all t.fits && (pack t.bits (xs.map t.index) == v)

theorem tally_join {t : Table} {xs ys : List Cell} {u v : Nat}
    (x : tally t xs u = true) (y : tally t ys v = true) :
    tally t (ys ++ xs) (u+v) = true := by
  simp only [tally,Bool.and_eq_true,beq_iff_eq] at *
  rw [List.all_append,List.map_append,pack_append,x.1,y.1,x.2,y.2,Nat.add_comm]
  exact ⟨rfl,rfl⟩

/-- The walk uses the same packed updates as `departures`. Legality is
already a separate obligation of the Atlas certificate. -/
def advance (b : Zone) : Nat → Packed → Packed
  | 0, s => s
  | n+1, s => advance b n (b.bump s)

variable {b : Zone} {p q r : Packed} {n m : Nat}

theorem split (b : Zone) (p : Packed) (n m : Nat) :
    advance b (n+m) p = advance b m (advance b n p) ∧
    departures b (n+m) p = departures b n p ++ departures b m (advance b n p) := by
  induction n generalizing p with
  | zero => simp [advance,departures]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [advance,departures,List.cons_append,(ih (b.bump p)).1,(ih (b.bump p)).2, and_self]

def block (b : Zone) (p : Packed) (n : Nat) (key : Cell → Cell) :=
  (departures b n p).reverse.map key

def inspect (b : Zone) (c f : Table) (p q : Packed) (n u v : Nat) :=
  decide (advance b n p = q) &&
    tally c (block b p n (lineKey b.drift)) u &&
    tally f (block b p n (driftKey b.drift)) v

variable {c f : Table} {u v s t : Nat}

theorem join (x : inspect b c f p q n u v = true) (y : inspect b c f q r m s t = true) :
    inspect b c f p r (n+m) (u+s) (v+t) = true := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,block] at x y ⊢
  rw [(split b p n m).1,(split b p n m).2,x.1.1,List.reverse_append,List.map_append,
    List.map_append]
  exact ⟨⟨y.1.1,tally_join x.1.2 y.1.2⟩,tally_join x.2 y.2⟩

theorem complete (ok : inspect b c f p q n c.code f.code = true)
    (short : n < 2^c.bits ∧ n < 2^f.bits) :
    c.valid (block b p n (lineKey b.drift)) = true ∧
    f.valid (block b p n (driftKey b.drift)) = true := by
  have size (w : Packed) (i : Nat) : (departures b i w).length = i := by
    induction i generalizing w with
    | zero => rfl
    | succ i ih => simp [departures,ih]
  simp only [inspect,tally,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Table.valid,Bool.and_eq_true,decide_eq_true_eq,block,List.length_map,
    List.length_reverse,size]
  exact ⟨⟨⟨short.1,ok.1.2.1⟩,ok.1.2.2⟩,⟨⟨short.2,ok.2.1⟩,ok.2.2⟩⟩

end AtlasFrontier.Histogram
