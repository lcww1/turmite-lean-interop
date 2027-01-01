import Sample418.Partial
open AtlasFrontier.Sample418.Partial

local instance (i : Nat) : Decidable (Window i) := by unfold Window; infer_instance

def main : IO Unit := do
  for i in [0:1796] do
    if Window i then
      let z := lost i
      IO.println s!"{i},{z.1}:{z.2}:8:equal"
