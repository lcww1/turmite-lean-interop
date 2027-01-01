import Sample418.Length
open AtlasFrontier.Sample418

def main : IO Unit := do
  IO.println "rule,span,gx,gy,offset,x,y,before,after"
  for (_,r) in byLength do
    for q in r.probes do
      IO.println s!"{r.rule},{r.span},{r.step.1},{r.step.2},{q.offset},{q.site.1},{q.site.2},{q.before},{q.after}"
