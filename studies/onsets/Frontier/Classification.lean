module

public import Frontier.Block

@[expose] public section


/-! What an entrance proves for paths from finitely painted initial states.
The quantifiers over alternative tapes allow arbitrary support. -/
namespace AtlasFrontier
open TurmiteLean.Highways.Frontier TurmiteInterop TurmiteInterop.Itinerary
set_option autoImplicit false
variable {b : Zone} {a z : Packed} {p T m : Nat} {flex : Bool}

abbrev ant (b : Zone) := PowerTransfer.word b.word
abbrev alphabet (b : Zone) := PowerTransfer.lastPhase b.word

def Flexible (b : Zone) (s : State) (p : Nat) : Prop :=
  (∀ d, 0 < d → ∃ r, Valid (ant b) r ∧ Follows (ant b) s r ∧
    LeastLag (ObsPeriod (machine (ant b) (alphabet b)) (encode r (alphabet b))) (p*d)) ∧
  ∃ r, Valid (ant b) r ∧ Follows (ant b) s r ∧
    ¬ Steady.Highway (machine (ant b) (alphabet b)) (encode r (alphabet b))

def Rigid (b : Zone) (s : State) (p : Nat) : Prop :=
  ∃ K, ∀ r, Valid (ant b) r → Follows (ant b) s r →
    Repeats (ant b) r K p b.drift ∧
    LeastLag (ObsPeriod (machine (ant b) (alphabet b)) (encode r (alphabet b))) p

/-- All conclusions refer to the whole path from s, including any prehistory. -/
structure Classified (b : Zone) (s : State) (T p m : Nat) (flex : Bool) : Prop where
  translates : Translates (ant b) s T p b.drift
  least : LeastLag (PosPeriod (ant b) s) p
  visits : ∃ h : Plan (ant b) s, h.N = T ∧ h.p = p ∧ h.v = b.drift ∧
    ∀ K, h.Clear K → h.MinimumVisits K m
  outcome : if flex then Flexible b s p else Rigid b s p

/-- The same finite evidence works for the prepared and conditional paths.
No blank entrance is a field of this structure. -/
structure Evidence (b : Zone) (a z : Packed) (p m : Nat) (flex : Bool) : Prop where
  continuation : ∀ s, b.Entry a s → b.Tail p s
  checked : b.replay p a = some z
  minimal : checkLeast (departures b p a) b.drift p = true
  count : checkMinimum ((departures b p a).reverse.map (driftKey b.drift)) m = true
  rotation : rotationTest (ant b) m = flex

theorem Evidence.classify (e : Evidence b a z p m flex)
    {s : TurmiteLean.Highways.State} (ok : Valid (ant b) (PowerTransfer.state s))
    (painted : Painted (PowerTransfer.state s))
    (hit : b.Entry a (runFrom b.word s T)) :
    Classified b (PowerTransfer.state s) T p m flex := by
  have tail := e.continuation _ hit
  have tr := translation tail
  have block_eq := actual_block hit e.checked
  have least := checkLeast_sound ok tail.1 tail.2.1 tr (by rw [← block_eq]; exact e.minimal)
  let h : Plan (ant b) (PowerTransfer.state s) :=
    ⟨T,p,b.drift,ok,tail.1,tail.2.1,tr,least.2⟩
  have test : checkMinimum h.keys m = true := by
    have count := e.count
    rw [block_eq] at count
    exact count
  refine ⟨tr,least,⟨h,rfl,rfl,rfl,fun _ c => h.minimum_of_check c test⟩,?_⟩
  obtain ⟨L,clear⟩ := h.clear_exists
  obtain ⟨xs,zero⟩ := painted
  obtain ⟨A,_,away⟩ := avoids h.tr h.positive h.moves xs
  have late : h.Clear (max L A) :=
    ⟨Nat.lt_of_lt_of_le clear.1 (Nat.le_max_left _ _),fun t ht => clear.2 t (by omega)⟩
  have rot := h.rotation_iff (fun t ht _ => zero _ (away t (by omega)))
    (h.minimum_of_check late test)
  rw [e.rotation] at rot
  have len := PowerTransfer.alphabet b.word
  split
  next yes =>
    have f := rot.mpr yes
    exact ⟨h.all_multiples len late f,h.aperiodic len late f⟩
  next no =>
    have rigid := mt rot.mp no
    exact ⟨max L A,fun r valid same =>
      ⟨h.uniform late rigid valid same,h.least_rigid len late rigid valid same⟩⟩

/-- Unconditional. The finite panel is the initial state, with its own pose. -/
theorem Evidence.prepared (e : Evidence b a z p m flex) :
    Classified b (PowerTransfer.state (b.expand a)) 0 p m flex := by
  apply e.classify
  · apply PowerTransfer.valid
    exact fun _ => Nat.mod_lt _ (List.length_pos_iff.mpr b.word.nonempty)
  · refine ⟨b.frame.cells,fun c hc => ?_⟩
    have outside : ¬ b.frame.Inside c := fun h => hc (b.frame.covers h)
    simp [PowerTransfer.state,Zone.expand,Zone.raw,outside]
  · exact b.prepared a

/-- Conditional on precisely the original Atlas entrance, with the original
blank pose, physical time, forward-ray scope and literal alphabet. -/
theorem Evidence.blank (e : Evidence b a z p m flex)
    (hit : b.Entry a (TurmiteLean.Highways.orbit b.word T)) :
    Classified b blank T p m flex := by
  apply e.classify (s := TurmiteLean.Highways.blank) (valid_blank _)
    ⟨[],fun _ _ => rfl⟩
  have same := run_orbit b.word 0 T
  rw [Nat.zero_add] at same
  rw [← same] at hit
  exact hit

end AtlasFrontier
