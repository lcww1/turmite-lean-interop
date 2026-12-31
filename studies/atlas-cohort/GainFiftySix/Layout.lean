import GainFiftySix.Shared
import GainFortyEight.Layout

/-! The endpoint admits 143 minimal tiled origins. Of the 16 that
read all 37 probe sites in one tile, four are incompatible with
the proposed future 400 × 400 extension. -/
namespace AtlasFrontier.GainFiftySix
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainThirtyTwo.Projection (Single alignment)
open GainForty (Plan)
open GainFortyEight (empty)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

set_option Elab.async false

abbrev saved := decode grid at58720256
def tight : Replay.Frame := ⟨-182,-189,374,372,3⟩

private theorem left : empty saved (-184) (-192) 2 384 = true := by decide +kernel
private theorem right : empty saved 192 (-192) 8 384 = true := by decide +kernel
private theorem bottom : empty saved (-182) (-192) 374 3 = true := by decide +kernel
private theorem upper : empty saved (-182) 183 374 9 = true := by decide +kernel

theorem reduced : ∃ b, saved = decode tight b := by
  have old := Balance.fits_decode grid at58720256
  refine (Balance.encodable_iff tight saved).mpr ⟨?_,old.2⟩
  intro z nz
  have region : -184 ≤ z.1 ∧ z.1 < 200 ∧ -192 ≤ z.2 ∧ z.2 < 192 := old.1 z nz
  have a := GainFortyEight.empty.off left nz
  have b := GainFortyEight.empty.off right nz
  have c := GainFortyEight.empty.off bottom nz
  have d := GainFortyEight.empty.off upper nz
  simp only [Replay.Frame.Inside,tight]
  omega

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨34,by decide +kernel⟩,⟨12,by decide +kernel⟩,
   ⟨31,by decide +kernel⟩,⟨31,by decide +kernel⟩⟩

theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -182 ∧ 191 < f.west+f.width ∧ f.south ≤ -189 ∧ 182 < f.south+f.height) ∧
      3 ≤ f.bits := by
  obtain ⟨b,h⟩ := reduced
  have high : 2^2 ≤ saved.symbols (32,-188) := by decide +kernel
  rw [GainEight.encodings (k := 2) h limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a) (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    384 ≤ f.width ∧ 384 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def candidate (o : Cell) : Replay.Frame := ⟨o.1,o.2,384,384,3⟩

def origins : List Cell :=
  (List.range 11).flatMap fun (i : Nat) =>
    (List.range 13).map fun (j : Nat) => ((i:Int)-192,(j:Int)-201)

theorem optimal_origins :
    origins.Nodup ∧ origins.length = 143 ∧
    ∀ o, o ∈ origins ↔ ∃ b, saved = decode (candidate o) b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,candidate]
  constructor
  · rintro ⟨i,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨(x+192).toNat,by omega,(y+201).toNat,by omega,by omega,by omega⟩

def placements : List Cell :=
  ([-192,-191,-183,-182] : List Int).flatMap fun x =>
    (List.range 4).map fun (j : Nat) => (x,(j:Int)-201)

theorem compatible : placements.Nodup ∧ placements.length = 16 ∧
    ∀ o, o ∈ placements ↔ (∃ b, saved = decode (candidate o) b) ∧ Single (candidate o) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible,alignment]
  simp only [placements,List.mem_flatMap,List.mem_map,List.mem_cons,List.mem_range,
    List.not_mem_nil,or_false,Prod.mk.injEq,candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨a,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨x,by omega,(y+201).toNat,by omega,rfl,by omega⟩

def extensions := placements.filter (fun o => decide (o.1 ≠ -183))

/-- Padding cannot repair the x = -183 alignment. Adding a tile on the
left misses 201 while adding it on the right misses -189. -/
theorem extendible : extensions.Nodup ∧ extensions.length = 12 ∧
    ∀ o, o ∈ extensions ↔
      (∃ b, saved = decode (candidate o) b) ∧ ∃ p, p.source = candidate o ∧ Plan p := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [extensions,List.mem_filter,decide_eq_true_eq,compatible.2.2,possible]
  simp only [alignment,candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨⟨ok,one⟩,ne⟩
    refine ⟨ok,?_⟩
    have ys : y = -201 ∨ y = -200 ∨ y = -199 ∨ y = -198 := by omega
    by_cases far : x ≤ -191
    · have xs : x = -192 ∨ x = -191 := by omega
      refine ⟨⟨x,y,24,24,0,1,0,1,3⟩,rfl,?_⟩
      rcases xs with rfl|rfl <;> rcases ys with rfl|rfl|rfl|rfl <;>
        simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
          Continue.Padding.height,Replay.Frame.Inside] <;> decide
    · have xs : x = -182 := by omega
      refine ⟨⟨x,y,24,24,1,0,0,1,3⟩,rfl,?_⟩
      subst x
      rcases ys with rfl|rfl|rfl|rfl <;>
        simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
          Continue.Padding.height,Replay.Frame.Inside] <;> decide
  · rintro ⟨ok,p,same,plan⟩
    simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at same
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside] at plan
    omega

end AtlasFrontier.GainFiftySix
