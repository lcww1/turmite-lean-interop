import LastFailure.Inventory

/-! Check one proposed hull for an entire interval of starts. Every
departure belongs to the union block. Four possibly different witnesses
in the common block force all four faces. Singletons always suffice. -/
namespace AtlasFrontier.LastFailure
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
set_option autoImplicit false

structure Profile where
  lo : Nat
  stop : Nat
  box : Panel

def slice (xs : List Cell) (l u : Nat) := (xs.drop l).take (u-l)

theorem slice_mem {x : Cell} {xs : List Cell} {l u : Nat} :
    x ∈ slice xs l u ↔ ∃ (i : Nat) (hi : i < xs.length), l ≤ i ∧ i < u ∧ xs[i] = x := by
  rw [slice,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    have g := h
    simp only [List.length_take,List.length_drop] at g
    exact ⟨l+i,by omega,by omega,by omega,by rw [List.getElem_take,List.getElem_drop]⟩
  · rintro ⟨i,h,lo,up,rfl⟩
    refine ⟨i-l,by simp only [List.length_take,List.length_drop]; omega,?_⟩
    rw [List.getElem_take,List.getElem_drop]
    simp [Nat.add_sub_of_le lo]

def Profile.check (g : Profile) (B : Panel) (p : Nat) (xs : List Cell) : Bool :=
  let W := g.box
  let all := slice xs g.lo (g.stop-1+p)
  let common := slice xs (g.stop-1) (g.lo+p)
  decide (g.lo < g.stop ∧ g.stop ≤ p) &&
    (all.all fun z => decide (W.Inside z ∧ B.Inside z)) &&
    (common.any fun z => decide (z.1 = W.west)) &&
    (common.any fun z => decide (z.1+1 = W.west+W.width)) &&
    (common.any fun z => decide (z.2 = W.south)) &&
    (common.any fun z => decide (z.2+1 = W.south+W.height))

variable {w : Word} {T p : Nat} {d : Cell} {xs D : List Cell} {B : Panel}

theorem Profile.sound {g : Profile} (walk : Path w T (p+p) xs)
    (ok : g.check B p xs = true) :
    g.lo < g.stop ∧ g.stop ≤ p ∧ ∀ r, g.lo ≤ r → r < g.stop →
      Hull w (T+r) p g.box ∧ ∀ x, g.box.Inside x → B.Inside x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨lt,le⟩,all⟩,a,ma,xa⟩,b,mb,xb⟩,c,mc,yc⟩,e,me,ye⟩ := ok
  refine ⟨lt,le,?_⟩
  intro r lo hi
  have inside (i : Nat) (ii : i < p) :
      g.box.Inside (orbit w (T+r+i)).cell ∧ B.Inside (orbit w (T+r+i)).cell := by
    refine all _ (slice_mem.mpr ⟨r+i,by rw [walk.1]; omega,by omega,by omega,?_⟩)
    rw [walk.2,Nat.add_assoc]
  have forced : Hull w (T+r) p g.box := by
    refine ⟨fun i h => (inside i h).1,?_⟩
    intro R closed hit z hz
    have common (x) (mem : x ∈ slice xs (g.stop-1) (g.lo+p)) : R x := by
      obtain ⟨i,h,l,u,rfl⟩ := slice_mem.mp mem
      rw [walk.2,show T+i=T+r+(i-r) by omega]
      exact hit _ (by omega)
    apply closed _ _ _ _ z (common a ma) (common b mb) (common c mc) (common e me)
    simp only [Between,Panel.Inside] at *
    omega
  exact ⟨forced,forced.minimal _ (panel_closed B) (fun i h => (inside i h).2)⟩

def compile (d : Cell) (D : List Cell) (plan : List Profile) : List Row :=
  plan.map fun g => ⟨g.lo,g.stop,height D g.box d⟩

def covers (p : Nat) (rows : List Row) :=
  (List.range p).all fun i => rows.any fun a => decide (a.lo ≤ i ∧ i < a.stop)

theorem sound (tr : Translation.Events w d p T) (hp : 0 < p) (hd : d ≠ (0,0))
    (inv : Inventory w T p d B D) (walk : Path w T p xs) (plan : List Profile)
    (ok : (plan.all fun g => g.check B p (xs ++ xs.map (shift d 1))) = true)
    (all : covers p (compile d D plan) = true) :
    Correct w T p d (compile d D plan) := by
  simp only [covers,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at all
  refine ⟨hp,all,?_⟩
  intro a ma
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp ma
  obtain ⟨lt,le,h⟩ := Profile.sound (walk.twice tr) (List.all_eq_true.mp ok g m)
  refine ⟨lt,le,?_⟩
  intro i l u k
  obtain ⟨hull,sub⟩ := h i l u
  exact cycle tr hp hd inv hull sub k

/-- Merge adjacent rows with equal heights, or split them for display. -/
def refines (p : Nat) (before after : List Row) : Bool :=
  covers p after && (after.all fun b =>
    decide (b.lo < b.stop ∧ b.stop ≤ p) &&
    (List.range b.stop).all fun i => decide (i < b.lo) ||
      before.any fun a => decide (a.lo ≤ i ∧ i < a.stop ∧ a.cycles = b.cycles))

theorem Correct.regroup {before after : List Row} (h : Correct w T p d before)
    (ok : refines p before after = true) : Correct w T p d after := by
  simp only [refines,covers,List.all_eq_true,List.mem_range,List.any_eq_true,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  refine ⟨h.positive,ok.1,?_⟩
  intro a mem
  obtain ⟨⟨lt,le⟩,f⟩ := ok.2 a mem
  refine ⟨lt,le,?_⟩
  intro i l u k
  obtain ⟨b,m,lo,hi,e⟩ := (f i u).resolve_left (by omega)
  rw [← e]
  exact (h.valid _ m).2.2 _ lo hi k

end AtlasFrontier.LastFailure
