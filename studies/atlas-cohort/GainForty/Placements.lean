import GainForty.Endpoint
import GainForty.Relocate

/-! How many minimum-size tiled snapshots of the proved endpoint can
also carry all thirty-seven probes in one tile? This is a layout test.
It says nothing about intermediate writes on a future trajectory. -/
namespace AtlasFrontier.GainForty
open TurmiteInterop TurmiteInterop.SparseReplay
open GainThirtyTwo.Projection (Single alignment)
set_option autoImplicit false

def candidate (o : Cell) : Replay.Frame := ⟨o.1,o.2,368,368,3⟩

def placements : List Cell :=
  (List.range 9).flatMap fun (i : Nat) =>
    (List.range 6).map fun (j : Nat) => ((i:Int)-183,(j:Int)-188)

theorem compatible :
    placements.Nodup ∧ placements.length = 54 ∧ ∀ o, o ∈ placements ↔
      (∃ b, saved = decode (candidate o) b) ∧ Single (candidate o) := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible,alignment]
  simp only [placements,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    candidate,Replay.Frame.Inside]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+183).toNat,by omega,(y+188).toNat,by omega,by omega,by omega⟩

/-- No whole-tile extension of the original grid can make the test a
single lookup. Relocation must change the tile origin modulo 16. -/
theorem must_repack {p : Continue.Padding} (eq : p.source = LLRRLLR.grid) :
    ¬ Single p.target := by
  intro good
  have lo := (alignment p.target).mp good
  have west : p.west = -184 := congrArg Replay.Frame.west eq
  simp only [Continue.Padding.target] at lo
  omega

/-- Require a 400 × 400 target to contain the numerically predicted
approach rectangle. These are layout constraints only. -/
def Plan (p : Continue.Padding) :=
  p.target.width = 400 ∧ p.target.height = 400 ∧
  p.target.Inside (-189,-197) ∧ p.target.Inside (201,189) ∧ Single p.target

def extensions : List Cell :=
  (List.range 8).flatMap fun (i : Nat) =>
    (List.range 6).map fun (j : Nat) => ((i:Int)-182,(j:Int)-188)

/-- All such extensions add exactly one tile on every side. -/
theorem margins {p : Continue.Padding} {o : Cell} {b : Snapshot}
    (encoded : saved = decode (candidate o) b) (same : p.source = candidate o) (ok : Plan p) :
    p.left = 1 ∧ p.right = 1 ∧ p.below = 1 ∧ p.above = 1 ∧
    -182 ≤ o.1 ∧ o.1 ≤ -175 ∧ -188 ≤ o.2 ∧ o.2 ≤ -183 := by
  have bounds := (possible (candidate o)).mp ⟨b,encoded⟩
  simp only [candidate,Continue.Padding.source,Replay.Frame.mk.injEq] at same bounds
  simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
    Continue.Padding.height,Replay.Frame.Inside] at ok
  omega

theorem extendible :
    extensions.Nodup ∧ extensions.length = 48 ∧ ∀ o, o ∈ extensions ↔
      (∃ b, saved = decode (candidate o) b) ∧ ∃ p, p.source = candidate o ∧ Plan p := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  simp only [extensions,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    refine ⟨(possible _).mpr ?_,⟨x,y,23,23,1,1,1,1,3⟩,rfl,?_⟩
    · simp only [candidate]
      omega
    simp only [Plan,alignment,Continue.Padding.target,Continue.Padding.width,
      Continue.Padding.height,Replay.Frame.Inside,true_and]
    omega
  · rintro ⟨⟨b,eq⟩,p,source,ok⟩
    have h := margins eq source ok
    simp only at h
    exact ⟨(x+182).toNat,by omega,(y+188).toNat,by omega,by omega,by omega⟩

end AtlasFrontier.GainForty
