import TurmiteInterop.GroupedVisits

/-! A finite way to localize all displacement classes with fewer than a
given number of visits. Remove a proposed cover, sort the remaining keys
and scan the groups. The cover need not be minimal. -/
namespace AtlasFrontier.Frequency
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

def covers (xs : List Cell) (m : Nat) (keep : Cell → Bool) : Bool :=
  let rest := xs.filter fun z => !(keep z)
  Grouped.enough m (Grouped.sort (rest.length.log2 + 1) rest)

theorem sound {xs : List Cell} {m : Nat} {keep : Cell → Bool}
    (ok : covers xs m keep = true) {z : Cell}
    (pos : 0 < xs.count z) (small : xs.count z < m) : keep z = true := by
  by_cases hz : keep z = true
  · exact hz
  let rest := xs.filter fun u => !(keep u)
  have same : rest.count z = xs.count z :=
    List.count_filter (p := fun u => !(keep u)) (by simp [hz])
  have inside : z ∈ rest := List.count_pos_iff.mp (same.symm ▸ pos)
  have perm := Grouped.sort_perm (rest.length.log2 + 1) rest
  have le := Grouped.enough_sound (m := m)
    (xs := Grouped.sort (rest.length.log2 + 1) rest) ok z (perm.mem_iff.mpr inside)
  rw [perm.count_eq z,same] at le
  omega

end AtlasFrontier.Frequency
