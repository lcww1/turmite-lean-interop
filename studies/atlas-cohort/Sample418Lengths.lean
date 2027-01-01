import Sample418.Length
open AtlasFrontier.Sample418

def main : IO Unit := do
  for (p,r) in byLength do
    IO.println s!"{r.rule},{p},{r.span},{r.probes.length}"
