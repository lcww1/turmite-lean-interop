import GainSixtyFour.Shared
import GainFiftySix.Layout

/-! The smallest tiled snapshot can no longer place all probes in one
tile. A single extra column of tiles restores the fast terminal test. -/
namespace AtlasFrontier.GainSixtyFour
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainThirtyTwo.Projection (Single alignment)
open GainForty (Plan)
open GainFortyEight (empty)
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev saved := decode grid at67108864
def tight : Replay.Frame := ⟨-184,-193,379,378,3⟩

private theorem east : empty saved 195 (-208) 5 400 = true := by decide +kernel
private theorem bottom : empty saved (-184) (-208) 379 15 = true := by decide +kernel
private theorem upper : empty saved (-184) 185 379 7 = true := by decide +kernel

theorem reduced : ∃ b, saved = decode tight b := by
  have old := Balance.fits_decode grid at67108864
  refine (Balance.encodable_iff tight saved).mpr ⟨?_,old.2⟩
  intro z nz
  have region : -184 ≤ z.1 ∧ z.1 < 200 ∧ -208 ≤ z.2 ∧ z.2 < 192 := old.1 z nz
  have a := GainFortyEight.empty.off east nz
  have b := GainFortyEight.empty.off bottom nz
  have c := GainFortyEight.empty.off upper nz
  simp only [Replay.Frame.Inside,tight]
  omega

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨32,by decide +kernel⟩,⟨-9,by decide +kernel⟩,
   ⟨43,by decide +kernel⟩,⟨27,by decide +kernel⟩⟩

theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -184 ∧ 194 < f.west+f.width ∧ f.south ≤ -193 ∧ 184 < f.south+f.height) ∧
      3 ≤ f.bits := by
  obtain ⟨b,h⟩ := reduced
  have high : 2^2 ≤ saved.symbols (44,-192) := by decide +kernel
  rw [GainEight.encodings (k := 2) h limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

/-- The stronger width bound holds regardless of the vertical placement. -/
theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a) (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    384 ≤ f.width ∧ 384 ≤ f.height ∧ 3 ≤ f.bits ∧ (Single f → 400 ≤ f.width) := by
  have := (possible f).mp ⟨a,eq⟩
  rw [alignment]
  omega

def origins : List Cell :=
  (List.range 6).flatMap fun (i : Nat) =>
    (List.range 7).map fun (j : Nat) => ((i:Int)-189,(j:Int)-199)

theorem optimal_origins :
    origins.Nodup ∧ origins.length = 42 ∧
    ∀ o, o ∈ origins ↔ ∃ b, saved = decode (GainFiftySix.candidate o) b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,GainFiftySix.candidate]
  constructor
  · rintro ⟨i,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨(x+189).toNat,by omega,(y+199).toNat,by omega,by omega,by omega⟩

def candidate (o : Cell) : Replay.Frame := ⟨o.1,o.2,400,384,3⟩
def placements : List Cell :=
  (List.range 9).flatMap fun (i : Nat) =>
    (List.range 2).map fun (j : Nat) => ((i:Int)-199,(j:Int)-199)

theorem compatible : placements.Nodup ∧ placements.length = 18 ∧
    ∀ o, o ∈ placements ↔ (∃ b, saved = decode (candidate o) b) ∧ Single (candidate o) := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible,alignment]
  simp only [placements,List.mem_flatMap,List.mem_map,List.mem_range,
    Prod.mk.injEq,candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨i,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨(x+199).toNat,by omega,(y+199).toNat,by omega,by omega,by omega⟩

def extensions := placements.filter (fun o => decide (o.1 ≠ -199))

/-- To reach the forecast rectangle, x = -199 is too far west. Every
other aligned origin can add a single row of tiles above the snapshot. -/
theorem extendible : extensions.Nodup ∧ extensions.length = 16 ∧
    ∀ o, o ∈ extensions ↔
      (∃ b, saved = decode (candidate o) b) ∧ ∃ p, p.source = candidate o ∧ Plan p := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [extensions,List.mem_filter,decide_eq_true_eq,compatible.2.2,possible]
  simp only [alignment,candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨⟨ok,one⟩,ne⟩
    refine ⟨ok,⟨x,y,25,24,0,0,0,1,3⟩,rfl,?_⟩
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside]
    refine ⟨True.intro,True.intro,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · rintro ⟨ok,p,same,plan⟩
    simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at same
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside] at plan
    omega

end AtlasFrontier.GainSixtyFour
