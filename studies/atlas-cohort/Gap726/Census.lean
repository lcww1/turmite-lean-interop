import Gap726.Columns

/-! Count pairs (multiplier, interrupted start) and triples with one
physical cell. Injectivity is proved by disjoint intervals and columns. -/
namespace AtlasFrontier.Short16.LLRRRLRLRRLLLR
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.Frontier LastFailure
open Diagonal (Contact)
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def times (r : Contact) := List.range' r.lo (r.stop-r.lo)
def starts (r : Contact) := (times r).map (fun i => (r.m,i))
def sitesAt (r : Contact) (i : Nat) :=
  (List.range (column r).height).map fun (n : Nat) => (r.m,i,(r.cell.1,r.cell.2+(n:Int)))
def occurrences (r : Contact) := (times r).flatMap (sitesAt r)

private theorem time_iff (r : Contact) (i : Nat) :
    i ∈ times r ↔ r.lo ≤ i ∧ i < r.stop := by
  simp only [times,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨n,hn,eq⟩
    omega
  intro h
  exact ⟨i-r.lo,by omega,by omega⟩

private theorem start_iff (r : Contact) (m i : Nat) : (m,i) ∈ starts r ↔ r.Covers m i := by
  simp [starts,Contact.Covers,time_iff,eq_comm,and_comm,and_assoc]

private theorem occur_iff (r : Contact) (m i : Nat) (z : Cell) :
    (m,i,z) ∈ occurrences r ↔ r.Covers m i ∧ z.1 = r.cell.1 ∧
      r.cell.2 ≤ z.2 ∧ z.2 ≤ top m := by
  simp only [occurrences,List.mem_flatMap,sitesAt,List.mem_map,List.mem_range,
    time_iff,Prod.ext_iff,Contact.Covers,column]
  constructor
  · rintro ⟨u,h,n,hn,rfl,rfl,hx,hy⟩
    omega
  rintro ⟨⟨rfl,h⟩,hx,hy,ht⟩
  exact ⟨i,h,(z.2-r.cell.2).toNat,by omega,rfl,rfl,by omega,by omega⟩

private theorem distinct_rows {α : Type} {rows : Contact → List α}
    (key : α → Nat × Nat) (hit : ∀ r x, x ∈ rows r → r.Covers (key x).1 (key x).2)
    (each : ∀ r, (rows r).Nodup) : (contacts.flatMap rows).Nodup := by
  have order : contacts.Pairwise (fun a b => a.m < b.m ∨ a.m = b.m ∧ a.stop ≤ b.lo) := by
    decide +kernel
  refine List.pairwise_flatMap.mpr ⟨fun r _ => each r,order.imp ?_⟩
  intro a b ord x hx y hy eq
  subst y
  obtain ⟨m,_,hi⟩ := hit a x hx
  obtain ⟨n,lo,_⟩ := hit b x hy
  omega

theorem distinct_starts : (contacts.flatMap starts).Nodup := by
  apply distinct_rows id (fun r x h => (start_iff r x.1 x.2).mp h)
  intro r
  apply List.pairwise_map.mpr
  exact (List.nodup_range' 1).imp (fun h e => h (congrArg Prod.snd e))

theorem distinct_occurrences : (contacts.flatMap occurrences).Nodup := by
  apply distinct_rows (fun x => (x.1,x.2.1))
    (fun r x h => ((occur_iff r x.1 x.2.1 x.2.2).mp h).1)
  intro r
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp
    intro a b ne eq
    simp only [Prod.mk.injEq] at eq
    omega
  apply (List.nodup_range' 1).imp
  intro i j ne x hx y hy eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg (fun t => t.2.1) eq)

private theorem late_row {m i : Nat} {r : Contact} (mem : r ∈ contacts) (hit : r.Covers m i) :
    0 < m ∧ waitFor m ≤ i := by
  have ok : (contacts.all fun a => decide (0 < a.m ∧ waitFor a.m ≤ a.lo)) = true :=
    by decide +kernel
  obtain ⟨rfl,lo,_⟩ := hit
  have h := of_decide_eq_true (List.all_eq_true.mp ok r mem)
  exact ⟨h.1,Nat.le_trans h.2 lo⟩

theorem starts_iff (m i : Nat) : (m,i) ∈ contacts.flatMap starts ↔
    0 < m ∧ waitFor m ≤ i ∧ ¬ Pass m (101300+i) := by
  simp only [List.mem_flatMap,start_iff]
  constructor
  · rintro ⟨r,mem,hit⟩
    exact ⟨(late_row mem hit).1,(late_row mem hit).2,(located mem hit).2⟩
  rintro ⟨hm,late,bad⟩
  exact (coverage m i hm late).mp bad

theorem occurrences_iff (m i j : Nat) (z : Cell) :
    j = 0 ∧ (m,i,z) ∈ contacts.flatMap occurrences ↔
    0 < m ∧ waitFor m ≤ i ∧ Blocks m i j z := by
  simp only [List.mem_flatMap,occur_iff]
  constructor
  · rintro ⟨eq,r,mem,hit,h⟩
    obtain ⟨pos,late⟩ := late_row mem hit
    exact ⟨pos,late,(column_iff _ _ _ pos late z).mpr ⟨eq,r,mem,hit,h⟩⟩
  rintro ⟨pos,late,block⟩
  exact (column_iff _ _ _ pos late z).mp block

/-- Counts use offset from 101300. Copy zero is forced, so the physical
cell, multiplier and offset determine a unique occurrence. -/
theorem census : (contacts.flatMap starts).Nodup ∧
    (contacts.flatMap starts).length = 1362 ∧
    (contacts.flatMap occurrences).Nodup ∧ (contacts.flatMap occurrences).length = 4184 :=
  ⟨distinct_starts,by decide +kernel,distinct_occurrences,by decide +kernel⟩

end AtlasFrontier.Short16.LLRRRLRLRRLLLR
