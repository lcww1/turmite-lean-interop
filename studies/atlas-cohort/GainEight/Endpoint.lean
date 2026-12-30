import GainEight.Bounds
import GainEight.Variants
import GainOnly.Tape

/-! Three bits suffice for every occupied site. The bounding rectangle
has a partial row and column of tiles. -/
namespace AtlasFrontier.GainEight
open TurmiteInterop TurmiteInterop.SparseReplay LLRRLLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def widen : Continue.Padding := ⟨-120,-128,17,16,5,4,5,4,4⟩
abbrev saved := decode grid at8388608

theorem transported : widen.check at8388608 wide = true := by decide +kernel

theorem common : decode GainOnly.pad.target wide = saved :=
  Continue.Padding.decode_eq transported

theorem reduced : saved = decode tight compact := Octa.Repack.decode_eq repacked

theorem final_pose : saved.cell = (10,16) ∧ saved.heading = .north := by decide +kernel

theorem limits : GainFour.Limits saved tight :=
  ⟨⟨-50,by decide +kernel⟩,⟨20,by decide +kernel⟩,
   ⟨25,by decide +kernel⟩,⟨-29,by decide +kernel⟩⟩

theorem witness : saved.symbols (-1,-1) = 6 := by decide +kernel

/-- Exact classification of lossless endpoint frames, including partial tiles. -/
theorem possible (f : Replay.Frame) :
    (∃ b, saved = decode f b) ↔
    (f.west ≤ -120 ∧ 137 < f.west + f.width ∧
     f.south ≤ -127 ∧ 122 < f.south + f.height) ∧ 3 ≤ f.bits := by
  have high : 2^2 ≤ saved.symbols (-1,-1) := by rw [witness]; decide
  rw [encodings (k := 2) reduced limits (by decide) high]
  simp only [Octa.Repack.contains,tight]
  omega

theorem minimum_tiled {f : Replay.Frame} {a : Snapshot}
    (eq : saved = decode f a)
    (width : f.width % 16 = 0) (height : f.height % 16 = 0) :
    272 ≤ f.width ∧ 256 ≤ f.height ∧ 3 ≤ f.bits := by
  have bounds := (possible f).mp ⟨a,eq⟩
  omega

def origins : List Cell :=
  (List.range 15).flatMap fun (i : Nat) => (List.range 7).map fun (j : Nat) => ((i:Int)-134,(j:Int)-133)

/-- List all origins for a minimum whole-tile rectangle using three-bit phases. -/
theorem optimal_origins :
    origins.Nodup ∧ origins.length = 105 ∧
    ∀ z : Cell, z ∈ origins ↔ ∃ b, saved = decode ⟨z.1,z.2,272,256,3⟩ b := by
  refine ⟨by decide +kernel,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [possible]
  simp only [origins,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,li,j,lj,ex,ey⟩
    omega
  · intro h
    exact ⟨(x+134).toNat,by omega,(y+133).toNat,by omega,by omega,by omega⟩

end AtlasFrontier.GainEight
