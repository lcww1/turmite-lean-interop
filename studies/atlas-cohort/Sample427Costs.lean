import Sample427.Minimum
open AtlasFrontier.Sample418 TurmiteInterop.Itinerary.Residue

private def showList (xs : List Nat) := String.intercalate " " (xs.map toString)

def main : IO Unit := do
  IO.println "rule,period,span,unfiltered,maximal,offsets,minimum"
  for (p,r) in byLength do
    let ds := maxima r.span p
    let ks := r.probes.map (fun q => q.offset)
    IO.println s!"{r.rule},{p},{r.span},{showList (maxima r.span 0)},{showList ds},{showList ks},{ds.length}"
