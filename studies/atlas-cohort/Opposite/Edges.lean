import Opposite.Incoming
import Opposite.Windows
import GapTypes.Tips

/-! From blank, a failed rectangle can have all four corners correct in
every copy. Here are the complete visibility intervals in two such gaps. -/
namespace AtlasFrontier.LastFailure.LLRL
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle
open TurmiteInterop.Replay TurmiteInterop.Itinerary
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
attribute [local irreducible] orbit

def Loss (m i : Nat) : Prop :=
  (m=2 ∧ 799 ≤ i ∧ i < 1161) ∨ (m=9 ∧ 1183 ≤ i ∧ i < 1799)

def Visible (m i : Nat) : Prop :=
  (m=2 ∧ 811 ≤ i ∧ i < 1065) ∨
  (m=9 ∧ ((1183 ≤ i ∧ i < 1403) ∨ (1415 ≤ i ∧ i < 1449) ∨
    (1567 ≤ i ∧ i < 1613)))

instance (m i : Nat) : Decidable (Loss m i) := by unfold Loss; infer_instance
instance (m i : Nat) : Decidable (Visible m i) := by unfold Visible; infer_instance

private def tip (m k : Nat) (g : Profile) : Cell :=
  (axis.high g.box+k*axis.u+((m-1:Nat):Int)*axis.u,axis.low g.box+k*axis.u)

private theorem test :
    ∀ m ∈ [2,9], ∀ k ∈ List.range 5, ∀ g ∈ plan,
    ∀ r ∈ List.range' g.lo (g.stop-g.lo),
      Loss m (r+384*k) →
      ((axis.idle (tip m k g) ∧ grid.read at256241.board (tip m k g) ≠ 0) ↔
        Visible m (r+384*k)) := by decide +kernel

private theorem some_cons {b : Diagonal.Band} {l : List Diagonal.Band}
    {P : Diagonal.Band → Prop} :
    (∃ x ∈ b :: l, P x) ↔ P b ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem band_test (m i : Nat) (h : Loss m i) :
    ¬ Good band.word (256241+i) (384*m) (scale (4,4) m) ∧
    Good band.word (256241+i+384*m) (384*m) (scale (4,4) m) := by
  have hm : 0 < m := by unfold Loss at h; omega
  rw [Nat.add_assoc,multiples _ _ hm,multiples _ _ hm]
  rcases h with ⟨rfl,l,r⟩|⟨rfl,l,r⟩ <;>
    simp only [Diagonal.accepts,bands,some_cons,Diagonal.Band.Includes,
      Diagonal.Band.Free,List.forall_mem_cons] <;> simp <;> omega

theorem corner_visibility (m i : Nat) (h : Loss m i) :
    ¬ Good band.word (256241+i) (384*m) (scale (4,4) m) ∧
      (axis.CornerHit band.word (256241+i) (384*m) (scale (4,4) m) ↔ Visible m i) := by
  obtain ⟨no,next⟩ := band_test m i h
  refine ⟨no,?_⟩
  let k := i/384
  let r := i%384
  have eq : r+384*k=i := Nat.mod_add_div i 384
  have hm : 0 < m := by unfold Loss at h; omega
  obtain ⟨g,mem,lo,hi⟩ := solver.cover r (by unfold r;omega)
  have e := solver.profile_edges (k:=k) hm mem lo hi
  rw [Nat.add_assoc,eq] at e
  have edges : axis.Edges band.word (256241+i) (384*m) (axis.X (tip m k g)) (axis.Y (tip m k g)) := by
    simpa [axis,tip,Diagonal.X,Diagonal.Y,Diagonal.rawX,Diagonal.rawY,Diagonal.wx,Diagonal.wy,
      Diagonal.sx,Diagonal.sy] using e
  have line := solver.tail.tip_iff (by omega) (by unfold Loss at h;omega) hm next edges
  rw [(Comparison.state_at seg256241).2.2] at line
  have inside : r ∈ List.range' g.lo (g.stop-g.lo) := by
    rw [List.mem_range'_1]
    omega
  have value := test m (by simp; unfold Loss at h; omega)
    k (by rw [List.mem_range];unfold k;unfold Loss at h;omega) g mem r inside (by rwa [eq])
  rw [eq] at value
  exact line.trans value

/-- At the very first loss
of the double lag, no corner in any copy witnesses the failure. -/
theorem corners_miss :
    Gap (fun S => Good band.word S 768 (8,8)) 256241 257040 ∧
    ¬ axis.CornerHit band.word 257040 768 (8,8) := by
  refine ⟨⟨⟨798,rfl,?_⟩,(band_test 2 799 (by decide)).1,257402,by decide,?_⟩,
    fun h => (by decide : ¬ Visible 2 799) ((corner_visibility 2 799 (by decide)).2.mp h)⟩
  · apply (multiples 798 2 (by decide)).mpr
    exact ⟨bands[1],List.getElem_mem _,by simp [bands,Diagonal.Band.Includes],by simp [bands,Diagonal.Band.Free]⟩
  apply (multiples 1161 2 (by decide)).mpr
  exact ⟨bands[1],List.getElem_mem _,by simp [bands,Diagonal.Band.Includes],by simp [bands,Diagonal.Band.Free]⟩

end AtlasFrontier.LastFailure.LLRL
