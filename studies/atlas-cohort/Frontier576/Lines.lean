import Frontier.Record
import TurmiteInterop.GroupedVisits

/-! Collapsing parallel lattice translates onto a whole line discards
residue information. These counts are a diagnostic on the same period. -/
namespace AtlasFrontier.Short.Through576
open TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false

def lineKey (v z : Cell) : Cell := (v.1*z.2 - v.2*z.1, 0)

def lineBlock (r : Record) :=
  (departures r.band r.period r.start).reverse.map (lineKey r.band.drift)

structure Comparison where
  row : Record
  minimum : Nat
  check : checkMinimum (lineBlock row) minimum = true

def Comparison.accepts (c : Comparison) :=
  rotationTest (ant c.row.band) c.minimum

end AtlasFrontier.Short.Through576
