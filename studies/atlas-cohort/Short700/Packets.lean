module

public import Short508.Sections

/-! Count the phase vectors on one sufficiently late transverse section
of a translating walk from blank. A packet lists one initial symbol per
visited drift class in the order certified by a table. The table can be
checked without enumerating the (possibly enormous) packet alphabet.
The drift classes and visit counts use the work of Atharva Jillhewar
and Tim McNamara credited in NOTICE.md. -/
@[expose] public section
namespace AtlasFrontier.Short700.Packets
open TurmiteInterop TurmiteInterop.Itinerary Short508.Sections
set_option autoImplicit false

abbrev Row := Cell × Nat
abbrev Table := List Row
abbrev Packet := List Nat

def expand (t : Table) := t.flatMap fun x => List.replicate x.2 x.1
def before (x y : Row) : Bool := x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.1.2 < y.1.2)

def ordered : Table → Bool
  | [] | [_] => true
  | x::y::ys => before x y && ordered (y::ys)

variable {t : Table} {w : Word} {p : Plan w blank} {C M : Nat}

private theorem order_aux (ord : ordered t = true) : t.Pairwise (fun x y => before x y) := by
  induction t with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [ordered,Bool.and_eq_true] at ord
      have rest := ih ord.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ord.1
      have a := ord.1
      have b := (List.pairwise_cons.mp rest).1 z hz
      simp [before] at a b ⊢
      omega

theorem distinct (ord : ordered t = true) : (t.map Prod.fst).Nodup := by
  refine List.Pairwise.map Prod.fst ?_ (order_aux ord)
  intro x y b eq
  simp [before,eq] at b

structure Census (p : Plan w blank) (t : Table) : Prop where
  ord : ordered t = true
  pos : (t.all fun x => decide (0 < x.2)) = true
  visits : (expand t).Perm p.keys

private theorem origin {k : Cell} (mem : k ∈ expand t) : k ∈ t.map Prod.fst := by
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp mem
  exact List.mem_map.mpr ⟨x,hx,(List.mem_replicate.mp e).2.symm⟩

private theorem number {x : Row} (d : (t.map Prod.fst).Nodup) (mem : x ∈ t) :
    (expand t).count x.1 = x.2 := by
  induction t with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at d
    rw [expand,List.flatMap_cons,List.count_append,List.count_replicate]
    change _ + (expand ys).count x.1 = x.2
    rcases List.mem_cons.mp mem with rfl | here
    · have no : x.1 ∉ expand ys := fun h => d.1 (origin h)
      rw [List.count_eq_zero_of_not_mem no]
      simp
    have ne : y.1 ≠ x.1 := fun e => d.1 (List.mem_map.mpr ⟨x,here,e.symm⟩)
    rw [ih d.2 here]
    simp [ne]

theorem Census.count (c : Census p t) {x : Row} (mem : x ∈ t) :
    p.keys.count x.1 = x.2 := by
  rw [← c.visits.count_eq]
  exact number (distinct c.ord) mem

theorem Census.present (c : Census p t) {x : Row} (mem : x ∈ t) : x.1 ∈ p.keys := by
  apply List.count_pos_iff.mp
  rw [c.count mem]
  exact of_decide_eq_true (List.all_eq_true.mp c.pos _ mem)

theorem Census.row (c : Census p t) {k : Cell} (mem : k ∈ p.keys) : ∃ x ∈ t, x.1 = k :=
  List.mem_map.mp (origin (c.visits.mem_iff.mpr mem))

def options (w : Word) (x : Row) := Short19.phases w x.2 0

def alphabet (w : Word) : Table → List Packet
  | [] => [[]]
  | x::xs => (options w x).flatMap fun a => (alphabet w xs).map (a::·)

def size (w : Word) (t : Table) := (t.map fun x => (options w x).length).prod

private theorem length_aux (as : List Nat) (ps : List Packet) :
    (as.flatMap fun a => ps.map (a::·)).length = as.length * ps.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem length (w : Word) (t : Table) : (alphabet w t).length = size w t := by
  induction t with
  | nil => simp [alphabet,size]
  | cons x xs ih =>
    rw [alphabet,length_aux,ih]
    simp [size]

theorem nodup (w : Word) (t : Table) : (alphabet w t).Nodup := by
  induction t with
  | nil => simp [alphabet]
  | cons x xs ih =>
    rw [alphabet,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro a _
      exact List.Pairwise.map (a::·) (by simp) ih
    have d : (options w x).Nodup := List.Pairwise.filter _ List.nodup_range
    refine List.Pairwise.imp ?_ d
    intro a b ne s hs u hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    simp [ne]

/-- Restrict a colouring to the visited classes. -/
def packet (t : Table) (f : Cell → Nat) : Packet := t.map fun x => f x.1

theorem mem (f : Cell → Nat) :
    packet t f ∈ alphabet w t ↔ ∀ x ∈ t, f x.1 ∈ options w x := by
  induction t with
  | nil => simp [packet,alphabet]
  | cons x xs ih => simp [packet,alphabet] at ih ⊢; exact fun _ => ih

private theorem lift_aux (d : (t.map Prod.fst).Nodup) {a : Packet} (ha : a ∈ alphabet w t) :
    ∃ f, packet t f = a := by
  induction t generalizing a with
  | nil =>
    simp [alphabet] at ha
    exact ⟨fun _ => 0,ha.symm⟩
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at d
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
    obtain ⟨f,rfl⟩ := ih d.2 hl
    refine ⟨fun k => if k = x.1 then b else f k,?_⟩
    simp only [packet,List.map_cons,ite_true,List.cons.injEq,true_and]
    refine List.map_congr_left fun y hy => ite_eq_right ?_
    exact fun e => d.1 (List.mem_map.mpr ⟨y,hy,e⟩)

theorem Census.lift (c : Census p t) {a : Packet} (ha : a ∈ alphabet w t) :
    ∃ f, packet t f = a := lift_aux (distinct c.ord) ha

/-- Read an actual initial section in the table's order. -/
def read (p : Plan w blank) (t : Table) (C : Nat) (b : State) (i : Nat) :=
  packet t fun k => b.symbols (site p C i k)

theorem Census.legal (c : Census p t) (r : Ready p C M) (f : Cell → Nat) (i : Nat) :
    packet t f ∈ alphabet w t ↔ ∀ k ∈ p.keys, Fits w blank (site p C i k) (f k) := by
  rw [mem]
  constructor
  · intro all k hk
    obtain ⟨x,hx,rfl⟩ := c.row hk
    rw [← r.phases hk,c.count hx]
    exact all x hx
  intro all x hx
  have a := all _ (c.present hx)
  rw [← r.phases (c.present hx),c.count hx] at a
  exact a

theorem Census.eq (c : Census p t) (b b' : State) (C i j : Nat) :
    (∀ k ∈ p.keys, b.symbols (site p C i k) = b'.symbols (site p C j k)) ↔
      read p t C b i = read p t C b' j := by
  rw [read,read,packet,packet,List.map_inj_left]
  constructor
  · exact fun a x hx => a _ (c.present hx)
  intro a k hk
  obtain ⟨x,hx,rfl⟩ := c.row hk
  exact a _ hx

/-- Exact image of all valid initial tapes that follow the reference path.
There is no eventual regularity constraint on the sequence of packets. -/
theorem Census.image (c : Census p t) (r : Ready p C M) (f : Nat → Packet) :
    (∃ b, Valid w b ∧ Follows w blank b ∧ read p t C b = f) ↔
      ∀ i, f i ∈ alphabet w t := by
  constructor
  · rintro ⟨b,ok,path,rfl⟩ i
    exact (c.legal r _ i).mpr fun k _ =>
      (follows_iff ok (congrFun path.2 0) path.1).mp path _
  intro all
  obtain ⟨g,get⟩ := Classical.skolem.mp (fun i => c.lift (all i))
  have pair := (r.decorate_iff g).mpr (fun i => (c.legal r (g i) i).mp (by rw [get];exact all i))
  refine ⟨decorate p C g,pair.1,pair.2,funext fun i => ?_⟩
  rw [← get i,read,packet,packet,List.map_inj_left]
  exact fun x hx => r.written _ (c.present hx) _

theorem Census.aligned (c : Census p t) (r : Ready p C M) {b b' : State}
    (vb : Valid w b) (pb : Follows w blank b) (vc : Valid w b') (pc : Follows w blank b')
    (q : Nat) (v : Cell) :
    Aligned w b b' q v ↔ ∃ d, q = p.p*d ∧ v = scale p.v d ∧
      ∃ Q, ∀ i, Q ≤ i → read p t C b (i+d) = read p t C b' i := by
  rw [r.aligned vb pb vc pc]
  simp only [c.eq]

theorem Census.spectrum (c : Census p t) (r : Ready p C M) {n : Nat}
    (len : w.turns.length = n+1) {b : State}
    (ok : Valid w b) (path : Follows w blank b) (q : Nat) :
    ObsPeriod (machine w n) (encode b n) q ↔ ∃ d, 0 < d ∧ q = p.p*d ∧
      ∃ Q, ∀ i, Q ≤ i → read p t C b (i+d) = read p t C b i := by
  rw [p.lag_iff len ok path]
  simp only [r.period,c.eq]

end AtlasFrontier.Short700.Packets
