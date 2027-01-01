import Sample418.Residue

/-! Recover the count in a drift class from a certified rectangle and
two snapshots. The list can contain unused cells. Such cells contribute
the same phase at both endpoints. -/
namespace AtlasFrontier.Grouped
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
set_option autoImplicit false

theorem residue (r : Short16.Entry) (a : Cell) (zs : List Cell)
    (nd : zs.Nodup)
    (cover : ∀ x, r.box.Inside x → (x ∈ zs ↔ driftKey r.c.drift x = driftKey r.c.drift a)) :
    amount (plan r) a % (ant r.c.band).turns.length =
    Residue.net (ant r.c.band).turns.length
      (zs.map (TurmiteLean.Highways.orbit r.c.word r.c.obs).symbols).sum
      (zs.map (TurmiteLean.Highways.orbit r.c.word (r.c.obs+r.c.lag)).symbols).sum := by
  have link (i : Nat) : walk (ant r.c.band) blank i =
      PowerTransfer.state (TurmiteLean.Highways.orbit r.c.word i) := by
    change walk (PowerTransfer.word r.c.word) (PowerTransfer.state TurmiteLean.Highways.blank) i = _
    rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]
  have inside (i : Nat) (hi : i < r.c.lag) :
      r.box.Inside (pos (ant r.c.band) blank (r.c.obs+i)) := by
    unfold pos
    rw [link]
    exact r.tight.cover i hi
  have eq := Residue.from_boards (v:=r.c.drift) (z:=a) (w:=ant r.c.band)
    (s:=blank) (N:=r.c.obs) (n:=r.c.lag) nd (fun i hi => cover _ (inside i hi))
  unfold Residue.total ink at eq
  rw [link,link] at eq
  exact eq

end AtlasFrontier.Grouped
