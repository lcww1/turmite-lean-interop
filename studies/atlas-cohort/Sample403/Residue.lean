import TurmiteInterop.VisitResidues
import Short2000.SampleBound

/-! Recover a count residue from two snapshots. A single physical cell
must represent all possible departures in the chosen drift class.
Nothing here assumes fewer visits than the alphabet size. -/
namespace AtlasFrontier.Sample403
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
set_option autoImplicit false
variable {w : Word} {z : Cell}

theorem residue (r : Short16.Entry) (a : Cell)
    (key : driftKey r.c.drift z = driftKey r.c.drift a)
    (unique : ∀ x, r.box.Inside x → driftKey r.c.drift x = driftKey r.c.drift z → x = z) :
    (TurmiteLean.Highways.orbit r.c.word (r.c.obs+r.c.lag)).symbols z =
    ((TurmiteLean.Highways.orbit r.c.word r.c.obs).symbols z + amount (plan r) a) %
      (ant r.c.band).turns.length := by
  have link (i : Nat) : walk (ant r.c.band) blank i =
      PowerTransfer.state (TurmiteLean.Highways.orbit r.c.word i) := by
    change walk (PowerTransfer.word r.c.word) (PowerTransfer.state TurmiteLean.Highways.blank) i = _
    rw [PowerTransfer.walk_eq,TurmiteLean.Highways.Memory.walk_blank]
  have cover (i : Nat) (hi : i < r.c.lag) :
      r.box.Inside (pos (ant r.c.band) blank (r.c.obs+i)) := by
    unfold pos
    rw [link]
    exact r.tight.cover i hi
  have e := Residue.isolated (v:=r.c.drift) (z:=z) (valid_blank _)
    (fun i hi => unique _ (cover i hi))
  rw [key] at e
  unfold ink at e
  rw [link,link] at e
  exact e


/-- Inequalities in a common residue ring suffice for the exact spatial
period of the count function. The integers in the probe need not be
the full counts. -/
theorem by_residues {p : Plan w blank} {r : Trial}
    (disp : p.v = scale r.step r.span) (checked : r.check = true) (d : Nat)
    (ok : ∀ q ∈ r.probes, amount p q.site % d = q.before ∧
          amount p (move r.step q.offset q.site) % d = q.after) (n : Nat) :
    Along p r.step n ↔ r.span ∣ n := by
  rw [along_iff]
  have dpos : 0 < r.span := by
    apply Classical.byContradiction
    intro h
    have eq : r.span = 0 := by omega
    exact p.moves (by rw [disp,eq];simp [scale])
  have full : Short1600.Spatial.Stable p r.step id r.span := by
    intro z
    rw [move,← disp]
    have key := driftKey_shift p.moves z 1
    simp only [scale,Int.natCast_one,Int.one_mul] at key
    unfold amount
    rw [key]
  constructor
  · intro h
    apply Nat.gcd_eq_right_iff_dvd.mp
    rcases Nat.eq_or_lt_of_le (Nat.gcd_le_right n dpos) with eq | lt
    · exact eq
    have smaller := stable_gcd n r.span h full
    have test := List.all_eq_true.mp checked _ (List.mem_range.mpr lt)
    rw [decide_eq_true (Nat.gcd_dvd_right n r.span),Bool.not_true,Bool.false_or] at test
    obtain ⟨q,mem,yes⟩ := List.any_eq_true.mp test
    obtain ⟨⟨k,hk⟩,ne⟩ := of_decide_eq_true yes
    obtain ⟨a,b⟩ := ok _ mem
    have same := smaller.multiple k q.site
    rw [← hk] at same
    exact (ne (a.symm.trans ((congrArg (fun x => x%d) same).trans b))).elim
  rintro ⟨k,rfl⟩
  exact full.multiple k

end AtlasFrontier.Sample403
