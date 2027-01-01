import Switch56

/-! Recover the first visit to the additional extreme from a point
seventeen steps before it. Reuse the existing replay blocks. -/
namespace AtlasFrontier.SwitchGuard.Row56
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
set_option Elab.async false
attribute [local irreducible] walk

private theorem prefixRun :
    Segment thin word FiftyFive.at56623104 FiftyFive.at57355264 732160 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append FiftyFive.block56639488 FiftyFive.block56655872) (Segment.append FiftyFive.block56672256 FiftyFive.block56688640)) (Segment.append (Segment.append FiftyFive.block56705024 FiftyFive.block56721408) (Segment.append FiftyFive.block56737792 FiftyFive.block56754176))) (Segment.append (Segment.append (Segment.append FiftyFive.block56770560 FiftyFive.block56786944) (Segment.append FiftyFive.block56803328 FiftyFive.block56819712)) (Segment.append (Segment.append FiftyFive.block56836096 FiftyFive.block56852480) (Segment.append FiftyFive.block56868864 FiftyFive.block56885248)))) (Segment.append (Segment.append (Segment.append (Segment.append FiftyFive.block56901632 FiftyFive.block56918016) (Segment.append FiftyFive.block56934400 FiftyFive.block56950784)) (Segment.append (Segment.append FiftyFive.block56967168 FiftyFive.block56983552) (Segment.append FiftyFive.block56999936 FiftyFive.block57016320))) (Segment.append (Segment.append (Segment.append FiftyFive.block57032704 FiftyFive.block57049088) (Segment.append FiftyFive.block57065472 FiftyFive.block57081856)) (Segment.append (Segment.append FiftyFive.block57098240 FiftyFive.block57114624) (Segment.append FiftyFive.block57131008 FiftyFive.block57147392))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append FiftyFive.block57163776 FiftyFive.block57180160) (Segment.append FiftyFive.block57196544 FiftyFive.block57212928)) (Segment.append (Segment.append FiftyFive.block57229312 FiftyFive.block57245696) (Segment.append FiftyFive.block57262080 FiftyFive.block57278464))) (Segment.append (Segment.append (Segment.append FiftyFive.block57294848 FiftyFive.block57311232) (Segment.append FiftyFive.block57327616 FiftyFive.block57344000)) (Segment.append (Segment.append FiftyFive.part57345024 FiftyFive.part57346048) (Segment.append FiftyFive.part57347072 FiftyFive.part57348096)))) (Segment.append (Segment.append (Segment.append (Segment.append FiftyFive.part57349120 FiftyFive.part57350144) (Segment.append FiftyFive.part57351168 FiftyFive.part57351680)) (Segment.append (Segment.append FiftyFive.part57352192 FiftyFive.part57352448) (Segment.append FiftyFive.part57352704 FiftyFive.part57352960))) (Segment.append (Segment.append (Segment.append FiftyFive.part57353216 FiftyFive.part57353472) (Segment.append FiftyFive.part57353728 FiftyFive.part57353984)) (Segment.append (Segment.append FiftyFive.part57354240 FiftyFive.part57354496) (Segment.append FiftyFive.part57354752 (Segment.append FiftyFive.part57355008 FiftyFive.part57355264)))))))

theorem visit : pos word blank 57355281 = (-309,602) := by
  have run : Segment thin word Extension.at52337059 FiftyFive.at57355264 5018205 :=
    ((Fifty.checked.append FiftyOne.checked).append FiftyTwo.checked).append
      ((FiftyThree.checked.append FiftyFour.checked).append prefixRun)
  have atStart : walk word blank 57355264 = decode thin FiftyFive.at57355264 := by
    rw [show 57355264 = 52337059 + 5018205 by decide,← join,Gap48.finish]
    exact run.destination
  rw [pos,show 57355281 = 57355264 + 17 by decide,← join,atStart]
  exact (by decide +kernel :
    pos word (decode thin FiftyFive.at57355264) 17 = (-309,602))

end AtlasFrontier.SwitchGuard.Row56
