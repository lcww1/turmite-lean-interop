import LastFailure.Seed

/-! Arbitrarily many gaps at fixed lag on finitely seeded LLR. -/
namespace AtlasFrontier.LastFailure.Seed
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier Rectangle FinalR.LLR
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

private theorem shape {r : Nat} (hr : r < 18) :
    ∃ W, Hull band.word (39+r) 18 W ∧
      ∀ x : Int, W.Inside (x,x) ↔ x = -1 ∧ 13 ≤ r ∧ r < 17 := by
  have ok : (Single.plan.all fun g =>
      g.check Single.broad 18 (Single.path ++ Single.path.map (shift (-1,-1) 1))) = true :=
    by decide +kernel
  have faces : ((List.range 18).all fun i => Single.plan.any fun g =>
      decide (g.lo ≤ i ∧ i < g.stop ∧
        ((g.box.west = -1 ∧ g.box.south + g.box.height = 0 ∧
          g.box.south ≤ -1 ∧ -1 < g.box.west + g.box.width ∧ 13 ≤ i ∧ i < 17) ∨
         (g.box.south + g.box.height ≤ g.box.west ∧ ¬ (13 ≤ i ∧ i < 17))))) = true :=
    by decide +kernel
  obtain ⟨g,m,cond⟩ := List.any_eq_true.mp (List.all_eq_true.mp faces r (List.mem_range.mpr hr))
  obtain ⟨lo,hi,h⟩ := of_decide_eq_true cond
  have bounds := Profile.sound (Single.walk.twice clock.events) (List.all_eq_true.mp ok g m)
  refine ⟨_,(bounds.2.2 _ lo hi).1,?_⟩
  intro x
  simp only [Panel.Inside]
  omega

private theorem diagonal {r k n : Nat} {V : Panel} (hr : r < 18)
    (v : Hull band.word (39+r+18*k) 18 V) :
    Sweep V (-1,-1) (dot n) ↔ 13 ≤ r ∧ r < 17 ∧ k ≤ n := by
  obtain ⟨W,h,face⟩ := shape hr
  have cells (i : Nat) : (track (39+r+18*k+i)).cell = shift (-1,-1) k (track (39+r+i)).cell := by
    rw [Nat.add_right_comm]
    exact congrArg Reading.cell (repeat_observe clock.events _ (by omega) k)
  have right : ∀ x, W.Inside x → V.Inside (shift (-1,-1) k x) := by
    apply h.minimal (fun x => V.Inside (shift (-1,-1) k x))
    · intro a b c e z ha hb hc he hz
      simp only [Between,Panel.Inside,shift] at *
      omega
    · intro i hi
      rw [← cells]
      exact v.cover i hi
  have left : ∀ x, V.Inside x → W.Inside (back (-1,-1) k x) := by
    apply v.minimal (fun x => W.Inside (back (-1,-1) k x))
    · intro a b c e z ha hb hc he hz
      simp only [Between,Panel.Inside,back] at *
      omega
    · intro i hi
      rw [cells,back_shift]
      exact h.cover i hi
  constructor
  · rintro ⟨x,j,hx,eq⟩
    have mem := left x hx
    have e : back (-1,-1) k x = (-1-(n:Int)+j+k,-1-(n:Int)+j+k) := by
      simp [dot,back,shift,Prod.ext_iff] at *
      omega
    rw [e,face] at mem
    omega
  rintro ⟨lo,hi,le⟩
  refine ⟨_,n-k,right _ ((face (-1)).mpr ⟨rfl,lo,hi⟩),?_⟩
  simp [dot,shift,Prod.ext_iff]; omega

/-- The mark lies at (−1−n,−1−n) at time zero. It never changes an
observation. At times 39+r+18k, the only failures are four consecutive
residues of each of the first n+1 cycles. -/
theorem gaps (n : Nat) (pos : 0 < n) (r k : Nat) (hr : r < 18) :
    (∃ V, Test (seeded n) (39+r+18*k) 18 (-1,-1) V) ↔
      ¬ (13 ≤ r ∧ r < 17 ∧ k ≤ n) := by
  obtain ⟨U,u⟩ := hull_exists band.word (39+r+18*k) (by decide : 0 < 18)
  rw [← diagonal hr u]
  have same : seeded n = fun t => paint (dot n) (track t) := funext (state n pos)
  rw [same]
  constructor
  · rintro ⟨V,v⟩ ⟨x,j,hx,eq⟩
    have ink : (paint (dot n) (track (39+r+18*k))).symbols (dot n) ≠ 0 := by simp [paint]
    have next : shift (-1,-1) 1 (dot n) = dot (n+1) := by
      simp [dot,shift,Prod.ext_iff]; omega
    have ne : dot (n+1) ≠ dot n := by simp [dot,Prod.ext_iff]; omega
    apply v.avoids ink _ ⟨x,j,u.minimal _ (panel_closed V) v.inside _ hx,eq⟩
    rw [next]
    simp only [paint,ne,ite_false,clean (n+1) (by omega)]
  intro miss
  have h := mt (diagonal hr u).mpr miss
  have good : Good band.word (39+r+18*k) 18 (-1,-1) := by
    rw [show 39+r+18*k = 39+(r+18*k) by omega,Single.schedule.query]
    simp [accepts,Single.rows]
    omega
  obtain ⟨V,v⟩ := good
  have copy : Rectangle band.word (39+r+18*k) (18*1)
      ((1:Int)*(-1:Int),(1:Int)*(-1:Int)) V := by simpa using v
  have tight := copy.reduce_lag (d := (-1,-1))
    (fun i hi => clock.events i (by omega)) (by decide) (by decide) (by decide) u
  exact ⟨U,transfer tight miss⟩

end AtlasFrontier.LastFailure.Seed
