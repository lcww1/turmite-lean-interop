import GainEight.Bounds
import GainThirtyTwo.Variants
import GainOnly.Tape

/-! Three bits suffice for every occupied site. The bounding rectangle
has a partial row and column of tiles. -/
namespace AtlasFrontier.GainThirtyTwo
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def widen : Continue.Padding := ⟨-168,-192,22,23,2,2,1,1,3⟩
abbrev saved := decode grid at33554432

theorem transported : widen.check at33554432 wide = true := by decide +kernel

theorem common : decode (GainOnly.screen.frame 3) wide = saved :=
  Continue.Padding.decode_eq transported

theorem reduced : saved = decode tight compact := Octa.Repack.decode_eq repacked

theorem final_pose : saved.cell = (18,36) ∧ saved.heading = .north := by decide +kernel

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨-47,by decide +kernel⟩,⟨1,by decide +kernel⟩,
   ⟨29,by decide +kernel⟩,⟨54,by decide +kernel⟩⟩

theorem witness : saved.symbols (34,-177) = 6 := by decide +kernel

/-- Exact classification of lossless endpoint frames, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -165 ∧ 180 < f.west + f.width ∧
     f.south ≤ -179 ∧ 167 < f.south + f.height) ∧ 3 ≤ f.bits := by
  have high : 2^2 ≤ saved.symbols (34,-177) := by rw [witness]; decide
  rw [GainEight.encodings (k := 2) reduced limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    352 ≤ f.width ∧ 352 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def origins : List Cell :=
  (List.range 7).flatMap fun (i : Nat) => (List.range 6).map fun (j : Nat) => ((i:Int)-171,(j:Int)-184)

/-- List all origins for a minimum whole-tile rectangle using three-bit phases. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 42 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ b, saved = decode ⟨z.1,z.2,352,352,3⟩ b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+171).toNat,by omega,(y+184).toNat,by omega,by omega,by omega⟩

end AtlasFrontier.GainThirtyTwo
