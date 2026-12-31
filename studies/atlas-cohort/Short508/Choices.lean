import Short508.Profile

/-! Realizing and recovering entire sequences of legal phase choices. -/
namespace AtlasFrontier.Short508.Choices
open TurmiteInterop TurmiteInterop.Itinerary
open Alphabet Sections LLLLLRLLLLRLLLLL
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

def emit (p : Packet) (k : Cell) :=
  if k = (0,-50) then symbol p.1
  else if k = (0,-28) then symbol p.2.1
  else if k = (2,-30) then symbol p.2.2.1
  else if k = (4,-32) then symbol p.2.2.2 else 0

def read (b : State) (i : Nat) : Packet :=
  let get := fun k => digit (b.symbols (site plan 9 i k))
  (get (0,-50),get (0,-28),get (2,-30),get (4,-32))

private theorem zero {k : Cell} (other : k ∉ active) (p : Packet) : emit p k = 0 := by
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at other
  unfold emit
  split <;> first | rfl | grind

private theorem allowed (k : Cell) (p : Packet) : allows k (emit p k) := by
  by_cases key : k ∈ active
  · rw [allows,ite_eq_left key]
    simp only [active,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with rfl|rfl|rfl|rfl <;> exact Alphabet.valid _
  rw [allows,ite_eq_right key]
  exact zero key _

def paint (f : Nat → Packet) : State := decorate plan 9 fun i => emit (f i)

private theorem written (f : Nat → Packet) (i : Nat) {k : Cell} (hk : k ∈ plan.keys) :
    (paint f).symbols (site plan 9 i k) = emit (f i) k :=
  ready.written (fun j => emit (f j)) hk i

theorem recover (f : Nat → Packet) (i : Nat) : read (paint f) i = f i := by
  have get {k : Cell} (m : k ∈ active) := written f i (occurs m)
  simp only [read,get (k:=(0,-50)) (by decide),get (k:=(0,-28)) (by decide),
    get (k:=(2,-30)) (by decide),get (k:=(4,-32)) (by decide)]
  change (digit (symbol (f i).1),digit (symbol (f i).2.1),
    digit (symbol (f i).2.2.1),digit (symbol (f i).2.2.2)) = f i
  simp [read_write]

theorem realize (f : Nat → Packet) :
    Valid w (paint f) ∧ Follows w blank (paint f) ∧ read (paint f) = f := by
  have pair := (ready.decorate_iff (fun i => emit (f i))).mpr
    (fun i k hk => (exact_phase hk i _).mpr (allowed k (f i)))
  exact ⟨pair.1,pair.2,funext (recover f)⟩

variable {b : State}

theorem stored (ok : Valid w b) (path : Follows w blank b)
    {k : Cell} (hk : k ∈ plan.keys) (i : Nat) :
    b.symbols (site plan 9 i k) = emit (read b i) k := by
  have law := (exact_phase hk i _).mp ((follows_iff ok (congrFun path.2 0) path.1).mp path _)
  by_cases key : k ∈ active
  · rw [allows,ite_eq_left key] at law
    simp only [active,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with rfl|rfl|rfl|rfl <;> exact (write_read law).symm
  rw [allows,ite_eq_right key] at law
  rw [law,zero key]

def Period (f : Nat → Packet) (d : Nat) := ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i

theorem packet_eq {c : State}
    (vb : Valid w b) (pb : Follows w blank b) (vc : Valid w c) (pc : Follows w blank c)
    (i j : Nat) :
    (∀ k ∈ plan.keys, b.symbols (site plan 9 i k) = c.symbols (site plan 9 j k)) ↔
      read b i = read c j := by
  constructor
  · intro same
    have get {k : Cell} (m : k ∈ active) := same k (occurs m)
    simp only [read,get (k:=(0,-50)) (by decide),get (k:=(0,-28)) (by decide),
      get (k:=(2,-30)) (by decide),get (k:=(4,-32)) (by decide)]
  intro eq k hk
  rw [stored vb pb hk,stored vc pc hk,eq]

theorem periods (ok : Valid w b) (path : Follows w blank b) (d : Nat) :
    plan.InitialPeriod b d ↔ Period (read b) d := by
  rw [ready.period]
  simp only [Period,packet_eq ok path ok path]

/-- The correspondence also reflects equality of two possibly distinct
observation streams up to any prescribed shift, including zero. -/
theorem aligned {c : State} (vb : Valid w b) (pb : Follows w blank b)
    (vc : Valid w c) (pc : Follows w blank c) (q : Nat) (v : Cell) :
    Aligned w b c q v ↔ ∃ d, q = 2320*d ∧ v = scale (6,-6) d ∧
      ∃ Q, ∀ i, Q ≤ i → read b (i+d) = read c i := by
  rw [ready.aligned vb pb vc pc]
  simp only [packet_eq vb pb vc pc]
  rfl

/-- In particular, aligned tails with no shift are exactly sequences that
differ in only finitely many sections. -/
theorem tails {c : State} (vb : Valid w b) (pb : Follows w blank b)
    (vc : Valid w c) (pc : Follows w blank c) :
    Aligned w b c 0 (0,0) ↔ ∃ Q, ∀ i, Q ≤ i → read b i = read c i := by
  rw [aligned vb pb vc pc]
  constructor
  · rintro ⟨d,e,_,same⟩
    simpa only [show d = 0 by omega,Nat.add_zero] using same
  exact fun h => ⟨0,rfl,by simp [scale],h⟩

theorem spectrum (ok : Valid w b) (path : Follows w blank b) (q : Nat) :
    ObsPeriod (machine w 15) (encode b 15) q ↔
      ∃ d, 0 < d ∧ q = 2320*d ∧ Period (read b) d := by
  rw [plan.lag_iff (show w.turns.length = 15+1 by decide) ok path]
  simp only [periods ok path]
  rfl

theorem painted_spectrum (f : Nat → Packet) (q : Nat) :
    ObsPeriod (machine w 15) (encode (paint f) 15) q ↔
      ∃ d, 0 < d ∧ q = 2320*d ∧ Period f d := by
  obtain ⟨ok,h,e⟩ := realize f
  rw [spectrum ok h,e]

/-- Every sequence of 1,296 symbols can be stored on visited cells of
the same trajectory, with its entire eventual period spectrum. -/
theorem code (f : Nat → Fin 1296) :
    ∃ b, Valid w b ∧ Follows w blank b ∧ (∀ i, number (read b i) = f i) ∧
      ∀ q, ObsPeriod (machine w 15) (encode b 15) q ↔
        ∃ d, 0 < d ∧ q = 2320*d ∧ ∃ Q, ∀ i, Q ≤ i → f (i+d) = f i := by
  let stream := fun i => packet (f i)
  obtain ⟨ok,path,get⟩ := realize stream
  refine ⟨paint stream,ok,path,fun i => by rw [get];exact number_packet _,fun q => ?_⟩
  rw [painted_spectrum]
  have inj (a b : Fin 1296) : packet a = packet b ↔ a = b :=
    ⟨fun e => by rw [← number_packet a,← number_packet b,e],congrArg _⟩
  simp only [Period,stream,inj]

end AtlasFrontier.Short508.Choices
