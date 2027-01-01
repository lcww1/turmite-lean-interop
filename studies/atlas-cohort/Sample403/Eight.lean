import Sample403.Residue
import Short2500Wide.Period790488Data
import Short2500Wide.Sparse

/-! Four pairs of isolated cells. Only the two endpoint symbols
at each cell are needed. No claim that a residue is the exact count. -/
namespace AtlasFrontier.Sample403
open TurmiteInterop TurmiteInterop.Itinerary Short1300.Mask Short2000.Triple
open Short2500Wide.LLRLRRLLRLLLLLL TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000
set_option Elab.async false
attribute [local irreducible] TurmiteLean.Highways.orbit

def test420 := trials[20]'(by decide)

private theorem one {r : Short16.Entry} (hc : r.c = claim)
    (hb : r.box = ⟨-683,180,514,537⟩)
    (start : Segment grid (ant band) initial at1299436 1299436)
    (finish : Segment grid (ant band) initial at2089924 2089924)
    {a : Cell} {n : Nat} (z : Cell)
    (key : driftKey (-420,420) z = driftKey (-420,420) a)
    (first : read grid at1299436.board z = 0)
    (last : read grid at2089924.board z = n)
    (unique : ∀ x : Cell, -683 ≤ x.1 → x.1 ≤ -170 → 180 ≤ x.2 → x.2 ≤ 716 →
      ∀ k : Int, x.1-z.1 = k*(-420) → x.2-z.2 = k*420 → x = z) :
    amount (plan r) a % 15 = n := by
  have rep : ∀ x, r.box.Inside x → driftKey r.c.drift x = driftKey r.c.drift z → x = z := by
    intro x inside h
    rw [hb] at inside
    simp only [TurmiteLean.Highways.Frontier.Panel.Inside] at inside
    rw [hc] at h
    change driftKey (-420,420) x = driftKey (-420,420) z at h
    simp only [driftKey,Prod.mk.injEq] at h
    exact unique x (by omega) (by omega) (by omega) (by omega)
      (copyIndex (-420,420) x - copyIndex (-420,420) z) (by omega) (by omega)
  have e := residue r a (by rw [hc];exact key) rep
  let criterion (c : Short62.Claim) (v : Nat) :=
    (TurmiteLean.Highways.orbit c.word (c.obs+c.lag)).symbols z =
      ((TurmiteLean.Highways.orbit c.word c.obs).symbols z + v) % (ant c.band).turns.length
  have convert : ∀ v, criterion r.c v → criterion claim v := by rw [hc];exact fun _ h => h
  have law := convert _ e
  unfold criterion at law
  rw [show claim.obs + claim.lag = 2089924 from rfl,
      show claim.obs = 1299436 from rfl,
      show claim.word = band.word from rfl,
      show (ant claim.band).turns.length = 15 from rfl] at law
  have f := congrFun (Short2500Wide.Sparse.state_at finish).2.2 z
  have g := congrFun (Short2500Wide.Sparse.state_at start).2.2 z
  have left := g.trans first
  have right := f.trans last
  have equality : (0+amount (plan r) a) % 15 = n :=
    (congrArg (fun v => (v+amount (plan r) a)%15) left.symm).trans
      (law.symm.trans right)
  rwa [Nat.zero_add] at equality

theorem probes {r : Short16.Entry} (hc : r.c = claim) (hb : r.box = ⟨-683,180,514,537⟩)
    (start : Segment grid (ant band) initial at1299436 1299436)
    (finish : Segment grid (ant band) initial at2089924 2089924) :
    ∀ q ∈ test420.probes, amount (plan r) q.site % 15 = q.before ∧
      amount (plan r) (move test420.step q.offset q.site) % 15 = q.after := by
  intro q mem
  change q ∈ [⟨210,(2,-64),2,0⟩,⟨140,(0,-40),11,12⟩,
    ⟨84,(0,-28),11,10⟩,⟨60,(0,74),11,9⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · constructor
    · apply one hc hb start finish (-418,356) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
    · apply one hc hb start finish (-628,566) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
  · constructor
    · apply one hc hb start finish (-420,380) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
    · apply one hc hb start finish (-560,520) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
  · constructor
    · apply one hc hb start finish (-420,392) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
    · apply one hc hb start finish (-504,476) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
  · constructor
    · apply one hc hb start finish (-420,494) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega
    · apply one hc hb start finish (-480,554) (by decide) (by decide +kernel) (by decide +kernel)
      intros;apply Prod.ext <;> dsimp <;> omega

end AtlasFrontier.Sample403
