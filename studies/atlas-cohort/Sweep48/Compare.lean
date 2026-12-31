import Sweep48.Core

/-! Match the two loss tables by rotating the order of their events.
Translation is allowed to depend on the row. -/
namespace AtlasFrontier.SwitchGuard.Loss48
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner Events
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
attribute [local irreducible] walk

def alignment := (Loss40.rows.drop 28 ++ Loss40.rows.take 28).zip rows

def delta (a b : Loss) : Cell := (b.site.1-a.site.1,b.site.2-a.site.2)

def distance (a b : Loss) := (delta a b).1.natAbs

def Match (a b : Loss) : Prop :=
  a.east = b.east ∧ a.north = b.north ∧ a.count = b.count ∧
  Loss40.pair a = pair b ∧
  shift (delta a b) a.landing = b.landing ∧
  (Loss40.displaced a).map (shift (delta a b)) = displaced b ∧
  delta a b = (if a.east then (distance a b : Int) else -(distance a b : Int),
               if a.north then (distance a b : Int) else -(distance a b : Int))

instance (a b : Loss) : Decidable (Match a b) := by unfold Match; infer_instance

theorem matching :
    alignment.map Prod.fst = Loss40.rows.drop 28 ++ Loss40.rows.take 28 ∧
    alignment.map Prod.snd = rows ∧
    (alignment.all fun p => decide (p.1 ∈ Loss40.rows ∧ p.2 ∈ rows ∧ Match p.1 p.2)) = true :=
  by decide +kernel

theorem shifts :
    (alignment.map fun p => distance p.1 p.2) =
      List.replicate 3 14 ++ List.replicate 14 12 ++ List.replicate 14 15 ∧
    (alignment.filter fun p => Loss40.lag p.1 != lag p.2).map (fun p => p.2.time) =
      [52330452,52330488,52330584] := by decide +kernel

/-- The untranslated sites surviving between the two groups. -/
def late := rows.drop 17

theorem partition :
    (rows.take 17).length = 17 ∧ late.length = 14 ∧
    (rows.take 17).getLast? = some r50352142 ∧ late.head? = some r52330140 ∧
    (rows.all fun r => decide
      ((r ∈ late → 52330140 ≤ r.time) ∧ (r ∉ late → r.time ≤ 50352142))) = true ∧
    ((alignment.filter fun p => distance p.1 p.2 == 15).map Prod.snd = late) :=
  by decide +kernel

theorem survivors (t : Nat) (lo : 50352142 ≤ t) (hi : t < 52330140)
    (sx sy : Bool) (z : Cell) :
    (Extreme sx sy (Reached word 50331648) z ∧ Extreme sx sy (Reached word t) z) ↔
      ∃ r ∈ late, r.east = sx ∧ r.north = sy ∧ r.site = z := by
  have live (r : Loss) (h : r ∈ rows) :
      Extreme r.east r.north (Reached word t) r.site ↔ r ∈ late := by
    rw [(correct r h).history.2.2.2.1 t (by omega)]
    have part := of_decide_eq_true (List.all_eq_true.mp partition.2.2.2.2.1 r h)
    constructor
    · intro lt
      apply Classical.byContradiction
      intro absent
      have := part.2 absent
      omega
    · intro present
      have := part.1 present
      omega
  constructor
  · rintro ⟨e,v⟩
    obtain ⟨r,h,rfl,rfl,rfl,_⟩ := (complete sx sy z _).mp ⟨e,rfl⟩
    exact ⟨r,(live r h).mp v,rfl,rfl,rfl⟩
  · rintro ⟨r,h,rfl,rfl,rfl⟩
    have m : r ∈ rows := List.mem_of_mem_drop h
    exact ⟨((complete _ _ _ _).mpr ⟨r,m,rfl,rfl,rfl,rfl⟩).1,(live r m).mpr h⟩

/-- The entire loss set at one landing is carried onto that at its
partner, including any companion. The two clocks can differ by row. -/
theorem same_losses (a b : Loss) (h : (a,b) ∈ alignment) (sx sy : Bool) (z : Cell) :
    (Extreme sx sy (Reached word (b.time-1)) z ∧ ¬ Extreme sx sy (Reached word b.time) z) ↔
      ∃ y, (Extreme sx sy (Reached word (a.time-1)) y ∧ ¬ Extreme sx sy (Reached word a.time) y) ∧
        shift (delta a b) y = z := by
  have m : a ∈ Loss40.rows ∧ b ∈ rows ∧ Match a b :=
    of_decide_eq_true (List.all_eq_true.mp matching.2.2 (a,b) h)
  obtain ⟨ha,hb,d,e,_,_,_,sites,_⟩ := m
  simp only [exact_losses b hb,Loss40.exact_losses a ha,← sites,List.mem_map,d,e]
  grind

end AtlasFrontier.SwitchGuard.Loss48
