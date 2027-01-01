import GainSeventyTwo.Shared
import GainSixtyFour.Layout

/-! A 400 × 384 snapshot fits the endpoint. Reading all probes in a
single tile now requires one extra row of tiles. -/
namespace AtlasFrontier.GainSeventyTwo
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
open GainThirtyTwo.Projection (Single alignment)
open GainForty (Plan)
open GainFortyEight (empty)
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
set_option Elab.async false

abbrev saved := decode grid at75497472
def tight : Replay.Frame := ⟨-189,-196,389,383,3⟩

private theorem west : empty saved (-200) (-208) 11 400 = true := by decide +kernel
private theorem bottom : empty saved (-189) (-208) 389 12 = true := by decide +kernel
private theorem upper : empty saved (-189) 187 389 5 = true := by decide +kernel

theorem reduced : ∃ b, saved = decode tight b := by
  have old := Balance.fits_decode grid at75497472
  refine (Balance.encodable_iff tight saved).mpr ⟨?_,old.2⟩
  intro z nz
  have region : -200 ≤ z.1 ∧ z.1 < 200 ∧ -208 ≤ z.2 ∧ z.2 < 192 := old.1 z nz
  have a := GainFortyEight.empty.off west nz
  have b := GainFortyEight.empty.off bottom nz
  have c := GainFortyEight.empty.off upper nz
  simp only [Replay.Frame.Inside,tight]
  omega

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨27,by decide +kernel⟩,⟨95,by decide +kernel⟩,
   ⟨28,by decide +kernel⟩,⟨27,by decide +kernel⟩⟩

theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -189 ∧ 199 < f.west+f.width ∧ f.south ≤ -196 ∧ 186 < f.south+f.height) ∧
      3 ≤ f.bits := by
  obtain ⟨b,h⟩ := reduced
  have high : 2^2 ≤ saved.symbols (28,-195) := by decide +kernel
  rw [GainEight.encodings (k := 2) h limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a) (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    400 ≤ f.width ∧ 384 ≤ f.height ∧ 3 ≤ f.bits ∧ (Single f → 400 ≤ f.height) := by
  have := (possible f).mp ⟨a,eq⟩
  rw [alignment]
  omega

def origins : List Cell :=
  (List.range 12).flatMap fun (i : Nat) =>
    (List.range 2).map fun (j : Nat) => ((i:Int)-200,(j:Int)-197)

theorem optimal_origins :
    origins.Nodup ∧ origins.length = 24 ∧
    ∀ o, o ∈ origins ↔ ∃ b, saved = decode (GainSixtyFour.candidate o) b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,GainSixtyFour.candidate]
  constructor
  · rintro ⟨i,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨(x+200).toNat,by omega,(y+197).toNat,by omega,by omega,by omega⟩

def candidate (o : Cell) : Replay.Frame := ⟨o.1,o.2,400,400,3⟩
def placements : List Cell :=
  (List.range 9).flatMap fun (i : Nat) =>
    (List.range 7).map fun (j : Nat) => ((i:Int)-199,(j:Int)-204)

theorem compatible : placements.Nodup ∧ placements.length = 63 ∧
    ∀ o, o ∈ placements ↔ (∃ b, saved = decode (candidate o) b) ∧ Single (candidate o) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible,alignment]
  simp only [placements,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,
    candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨i,_,j,_,_,_⟩
    omega
  · intro h
    exact ⟨(x+199).toNat,by omega,(y+204).toNat,by omega,by omega,by omega⟩

def extensions := placements.filter (fun o => decide (o.1 ≠ -199))

/-- A simultaneous placement of snapshot, probes and the predicted
approach rectangle is possible without any further padding. -/
theorem extendible : extensions.Nodup ∧ extensions.length = 56 ∧
    ∀ o, o ∈ extensions ↔
      (∃ b, saved = decode (candidate o) b) ∧ ∃ p, p.source = candidate o ∧ Plan p := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨x,y⟩
  rw [extensions,List.mem_filter,decide_eq_true_eq,compatible.2.2,possible]
  simp only [alignment,candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨⟨ok,one⟩,ne⟩
    refine ⟨ok,⟨x,y,25,25,0,0,0,0,3⟩,rfl,?_⟩
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside]
    refine ⟨True.intro,True.intro,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · rintro ⟨ok,p,same,plan⟩
    simp only [Continue.Padding.source,Replay.Frame.mk.injEq] at same
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside] at plan
    omega

end AtlasFrontier.GainSeventyTwo
