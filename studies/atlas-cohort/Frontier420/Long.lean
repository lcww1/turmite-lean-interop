import Frontier420.Profile
import Patch.LLRRRRLRRLRLRLRR

/-! Count supplied packed tile values at each checkpoint of the retained
continuation from 4,096 to 16,384. Every eighth endpoint is full. -/
namespace AtlasFrontier.Short.Through420.Long
open TurmiteInterop TurmiteInterop.SparseReplay AtlasFrontier.Patch.LLRRRRLRRLRLRLRR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false

def delta (a : Snapshot) (p : PatchReplay.Patch) : Nat × Nat × Nat :=
  (p.writes.length, 0, a.board.occupied)

def full (a : Snapshot) : Nat × Nat × Nat :=
  (0, a.board.occupied, a.board.occupied)

def entries : List (Nat × Nat × Nat) := [
  delta at4352 patch4352,
  delta at4608 patch4608,
  delta at4864 patch4864,
  delta at5120 patch5120,
  delta at5376 patch5376,
  delta at5632 patch5632,
  delta at5888 patch5888,
  full at6144,
  delta at6400 patch6400,
  delta at6656 patch6656,
  delta at6912 patch6912,
  delta at7168 patch7168,
  delta at7424 patch7424,
  delta at7680 patch7680,
  delta at7936 patch7936,
  full at8192,
  delta at8448 patch8448,
  delta at8704 patch8704,
  delta at8960 patch8960,
  delta at9216 patch9216,
  delta at9472 patch9472,
  delta at9728 patch9728,
  delta at9984 patch9984,
  full at10240,
  delta at10496 patch10496,
  delta at10752 patch10752,
  delta at11008 patch11008,
  delta at11264 patch11264,
  delta at11520 patch11520,
  delta at11776 patch11776,
  delta at12032 patch12032,
  full at12288,
  delta at12544 patch12544,
  delta at12800 patch12800,
  delta at13056 patch13056,
  delta at13312 patch13312,
  delta at13568 patch13568,
  delta at13824 patch13824,
  delta at14080 patch14080,
  full at14336,
  delta at14592 patch14592,
  delta at14848 patch14848,
  delta at15104 patch15104,
  delta at15360 patch15360,
  delta at15616 patch15616,
  delta at15872 patch15872,
  delta at16128 patch16128,
  full at16384]

theorem profile :
    entries.length = 48 ∧
    entries.countP (fun r => 0 < r.1) = 42 ∧
    entries.countP (fun r => 0 < r.2.1) = 6 ∧
    (entries.map Prod.fst).sum = 160 ∧
    (entries.map fun r => r.2.1).sum = 52 ∧
    (entries.map fun r => r.2.2).sum = 396 := by decide +kernel

end AtlasFrontier.Short.Through420.Long
