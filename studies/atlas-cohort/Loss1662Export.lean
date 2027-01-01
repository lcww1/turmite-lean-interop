import Loss1662
open AtlasFrontier.LastFailure.Loss1662

private def numbers (ms : List Nat) := String.intercalate " " (ms.map toString)
private def sites (zs : List (Int × Int)) :=
  String.intercalate " " (zs.map fun z => s!"{z.1}:{z.2}")

def main : IO Unit := do
  IO.println "lo,stop,min_x,max_negative_y,interrupted,shared,with_waits,singles,pair_left,pair_right"
  for s in book do
    if 2 ≤ s.ms.length then
      let b := strips.find? fun r => decide (r.lo ≤ s.lo ∧ s.stop ≤ r.stop)
      let left := (b.map Strip.left).getD []
      let right := (b.map Strip.right).getD []
      IO.println (String.intercalate "," [toString s.lo,toString s.stop,toString s.L,toString s.H,
        numbers s.ms,sites s.shared,sites s.kept,numbers s.cuts,numbers left,numbers right])
