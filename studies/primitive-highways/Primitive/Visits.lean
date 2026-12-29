module

public import Primitive.Geometry
@[expose] public section
set_option autoImplicit false
namespace Primitive.LLR
open TurmiteInterop TurmiteInterop.Itinerary

private theorem prior {z : Cell} (t : Nat) :
    rank X z t ≠ 0 ↔ ∃ u, u < t ∧ X u = z := by
  induction t with
  | zero => simp [rank]
  | succ t ih =>
    rw [rank]
    split
    next eq => exact ⟨fun _ => ⟨t,by omega,eq.symm⟩, by omega⟩
    next ne =>
      rw [ih]
      constructor
      · rintro ⟨u,h,e⟩; exact ⟨u,by omega,e⟩
      · rintro ⟨u,h,e⟩
        have hn : u ≠ t := fun g => ne (e.symm.trans (congrArg X g))
        exact ⟨u,by omega,e⟩

private theorem earlier {z : Cell} (t k : Nat) (h : k < rank X z t) :
    ∃ j, X j = z ∧ rank X z j = k := by
  induction t with
  | zero => simp [rank] at h
  | succ t ih =>
    rw [rank] at h
    split at h
    next e =>
      by_cases b : k < rank X z t
      · exact ih b
      · exact ⟨t,e.symm,by omega⟩
    next => exact ih h

theorem fresh (q : Nat) : rank X (site q) (69+18*q) = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,hu,e⟩ := (prior _).mp h
  have := (unique q u).mp e
  omega

private theorem test {a : Nat} {z : Cell} (fit : Fits ant blank z a)
    {k : Nat} (seen : ∃ t, X t = z ∧ rank X z t = k) :
    letter ant ((a+k)%3) = letter ant (k%3) := by
  obtain ⟨t,e,r⟩ := seen
  have ht := fit.2 t e
  rw [read_rank (valid_blank ant) rfl t] at ht
  change letter ant ((a+rank X z t)%3) = letter ant ((0+rank X (X t) t)%3) at ht
  rwa [e,r,Nat.zero_add] at ht

theorem first {z : Cell} (t : Nat) (e : X t = z) :
    ∃ u, X u = z ∧ rank X z u = 0 := by
  by_cases b : rank X z t = 0
  · exact ⟨t,e,b⟩
  · exact earlier t _ (by omega)

private theorem second {z : Cell} {t u : Nat} (e : X t = z) (f : X u = z) (ne : u ≠ t) :
    ∃ j, X j = z ∧ rank X z j = 1 := by
  have h : ∃ j, X j = z ∧ rank X z j ≠ 0 := by
    by_cases b : u < t
    · exact ⟨t,e,(prior t).mpr ⟨u,b,f⟩⟩
    · exact ⟨u,f,(prior u).mpr ⟨t,by omega,e⟩⟩
  obtain ⟨j,ej,hj⟩ := h
  by_cases b : rank X z j = 1
  · exact ⟨j,ej,b⟩
  · exact earlier j _ (by omega)

/-- Only visited sites are constrained. At the single visits, 0 and 1
both prescribe L. All other visited sites require LL at the first two reads. -/
def Admissible (s : State) : Prop :=
  (∀ q, s.symbols (site q) ≤ 1) ∧
  ∀ t, (∀ q, X t ≠ site q) → s.symbols (X t) = 0

variable {s : State}

theorem classify (ok : Valid ant s) (start : s.cell = (0,0)) (face : s.heading = .north) :
    pos ant s = X ↔ Admissible s := by
  have h : Follows ant blank s ↔ ∀ z, Fits ant blank z (s.symbols z) :=
    follows_iff ok start face
  constructor
  · intro path
    have fit := h.mp ⟨face,path⟩
    constructor
    · intro q
      have f := test (fit _) (first _ (hit q))
      have b : s.symbols (site q) < 3 := ok _
      by_cases e : s.symbols (site q) = 2
      · rw [e] at f; contradiction
      · omega
    · intro t miss
      rcases visits t with ⟨q,rfl⟩ | ⟨_,u,ne,e⟩
      · exact absurd (hit q) (miss q)
      have a := test (fit _) (first t rfl)
      have b := test (fit _) (second (t := t) rfl e ne)
      have c : s.symbols (X t) < 3 := ok _
      by_cases g : s.symbols (X t) = 1
      · rw [g] at b; contradiction
      by_cases f : s.symbols (X t) = 2
      · rw [f] at a; contradiction
      omega
  · intro good
    apply (fun x => (h.mpr x).2)
    intro z
    refine ⟨ok z,fun t e => ?_⟩
    change X t = z at e
    subst z
    rcases visits t with ⟨q,rfl⟩ | ⟨miss,_⟩
    · rw [read_rank (valid_blank ant) rfl]
      change letter ant ((s.symbols (X _) + rank X (X _) _)%3) =
        letter ant ((0 + rank X (X _) _)%3)
      rw [hit, fresh]
      have v := good.1 q
      have : s.symbols (site q) = 0 ∨ s.symbols (site q) = 1 := by omega
      rcases this with a|a <;> rw [a] <;> rfl
    · have hz : s.symbols (X t) = blank.symbols (X t) := good.2 t miss
      rw [hz]
      exact (reference (valid_blank ant) _).2 t rfl

theorem ray_read (ok : Valid ant s) (path : pos ant s = X) (q : Nat) :
    old ant s (69+18*q) = s.symbols (site q) := by
  rw [read_rank ok path, hit, fresh, Nat.add_zero, Nat.mod_eq_of_lt (ok _)]

theorem off_read (ok : Valid ant s) (path : pos ant s = X) (good : Admissible s)
    (t : Nat) (miss : ∀ q, X t ≠ site q) : old ant s t = old ant blank t := by
  rw [read_rank ok path, read_rank (valid_blank ant) (X := X) rfl, good.2 t miss]
  rfl

end Primitive.LLR
