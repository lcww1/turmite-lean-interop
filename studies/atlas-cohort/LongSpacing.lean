import Mega16.LLRRRRLRRLRLRLRR

/-! Substitute any of the three timed proofs for the last complete Mega16 block. -/
namespace AtlasFrontier.LongSpacing
open TurmiteInterop TurmiteInterop.SparseReplay
open AtlasFrontier.Mega16.LLRRRRLRRLRLRLRR
open TurmiteLean.Highways.Frontier.LLRRRRLRRLRLRLRR (band)
set_option autoImplicit false

attribute [local irreducible] after16306905 at16760832 at16777216

/-- The previous frame transfer and the next 28 blocks stop at the common start.
This construction uses no proof of the final 16,384 moves. -/
theorem opening : Segment grid (ant band) initial at16760832 16760832 := by
  have a := (block16318464.append block16334848).append (block16351232.append block16367616)
  have b := (block16384000.append block16400384).append (block16416768.append block16433152)
  have c := (block16449536.append block16465920).append (block16482304.append block16498688)
  have d := (block16515072.append block16531456).append (block16547840.append block16564224)
  have e := (block16580608.append block16596992).append (block16613376.append block16629760)
  have f := (block16646144.append block16662528).append (block16678912.append block16695296)
  have g := (block16711680.append block16728064).append (block16744448.append block16760832)
  exact ((lifted8.append a).append (b.append c)).append ((d.append e).append (f.append g))

/-- The two complete boundary snapshots, frame and rule must all agree. -/
theorem complete (tail : Segment grid (ant band) at16760832 at16777216 16384) :
    Segment grid (ant band) initial at16777216 16777216 :=
  opening.append tail

end AtlasFrontier.LongSpacing
