import Sweep27.Check
import TurmiteInterop.CornerReplacement
import Switch16

/-! Reuse existing certificates to test three long column entries and a
simultaneous replacement. No assumption about the subsequent switch. -/
namespace AtlasFrontier.SwitchGuard.Distant
open TurmiteInterop TurmiteInterop.Itinerary TurmiteInterop.Itinerary.Corner
open TurmiteInterop.SparseReplay Fourteenth Events
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
set_option Elab.async false
attribute [local irreducible] walk

private theorem start : walk word blank 13631488 = decode thin at13631488 := by
  have s : Segment thin word Eighth.at8388608 at13631488 5242880 :=
    ((Ninth.checked.append Tenth.checked).append (Eleventh.checked.append Twelfth.checked)).append
      Thirteenth.checked
  rw [show 13631488=8388608+5242880 by decide,← join,extended.1]
  exact s.destination

private theorem advance {a b : Snapshot} {t n : Nat}
    (first : walk word blank t = decode thin a) (next : Segment thin word a b n) :
    walk word blank (t+n) = decode thin b := by
  rw [← join,first,next.destination]

private theorem s14019584 : walk word blank 14019584 = decode thin at14019584 :=
  advance start (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block13647872 block13664256) (Segment.append block13680640 (Segment.append block13697024 block13713408))) (Segment.append (Segment.append block13729792 (Segment.append block13746176 block13762560)) (Segment.append block13778944 (Segment.append block13795328 block13811712)))) (Segment.append (Segment.append (Segment.append block13828096 (Segment.append block13844480 block13860864)) (Segment.append block13877248 (Segment.append block13893632 block13910016))) (Segment.append (Segment.append block13926400 (Segment.append block13942784 block13959168)) (Segment.append block13975552 (Segment.append block13991936 block14008320))))) (Segment.append (Segment.append (Segment.append (Segment.append part14009344 part14010368) (Segment.append part14011392 (Segment.append part14012416 part14013440))) (Segment.append (Segment.append part14014464 (Segment.append part14015488 part14015744)) (Segment.append part14016000 (Segment.append part14016256 part14016512)))) (Segment.append (Segment.append (Segment.append part14016768 (Segment.append part14017024 part14017280)) (Segment.append part14017536 (Segment.append part14017792 part14018048))) (Segment.append (Segment.append part14018304 (Segment.append part14018560 part14018816)) (Segment.append part14019072 (Segment.append part14019328 part14019584))))))

def r14019719 : Loss := ⟨true,false,(354,329),3,14019719,(353,-355),(354,-355)⟩

private theorem probe14019719 :
    r14019719.test thin word at14019584 134 = true := by decide +kernel

private theorem s14068736 : walk word blank 14068736 = decode thin at14068736 :=
  advance s14019584 (Segment.append (Segment.append (Segment.append (Segment.append part14020608 part14021632) (Segment.append part14022656 (Segment.append part14023680 part14024704))) (Segment.append (Segment.append block14041088 block14057472) (Segment.append part14058496 (Segment.append part14059520 part14060544)))) (Segment.append (Segment.append (Segment.append part14061568 part14061824) (Segment.append part14062080 (Segment.append part14062336 part14062592))) (Segment.append (Segment.append part14063616 (Segment.append part14064640 part14065664)) (Segment.append part14066688 (Segment.append part14067712 part14068736)))))

def r14068753 : Loss := ⟨true,false,(355,328),1,14068753,(354,-356),(355,-356)⟩

private theorem probe14068753 :
    r14068753.test thin word at14068736 16 = true := by decide +kernel

private theorem s14161920 : walk word blank 14161920 = decode thin at14161920 :=
  advance s14068736 (Segment.append (Segment.append (Segment.append (Segment.append part14069760 part14070784) (Segment.append part14071808 (Segment.append part14072832 part14073856))) (Segment.append (Segment.append block14090240 (Segment.append block14106624 block14123008)) (Segment.append block14139392 (Segment.append block14155776 part14156032)))) (Segment.append (Segment.append (Segment.append part14156288 part14156544) (Segment.append part14156800 (Segment.append part14157056 part14157312))) (Segment.append (Segment.append part14157568 (Segment.append part14157824 part14158848)) (Segment.append part14159872 (Segment.append part14160896 part14161920)))))

def r14161953 : Loss := ⟨true,false,(357,328),2,14161953,(356,-358),(357,-358)⟩

private theorem probe14161953 :
    r14161953.test thin word at14161920 32 = true := by decide +kernel


private theorem here : Sweep22.test thin word true false (353,-355) at14019584 134 = true :=
  by decide +kernel

def Gone (z : Cell) (t : Nat) : Prop :=
  Extreme true false (Reached word t) z ∧ ¬ Extreme true false (Reached word (t+1)) z

theorem three :
    Gone (354,329) 14019718 ∧ rank (pos word blank) (354,329) 14019718 = 3 ∧
    pos word blank 14019718 = (353,-355) ∧ pos word blank 14019719 = (354,-355) ∧
    (329 : Int) - (-355) = 684 := by
  obtain ⟨e,d,s,h,b,n⟩ := Loss.witness Landing.first_three s14019584 probe14019719 rfl
  refine ⟨⟨e,e.loss_iff.mpr ?_⟩,d,s,h,by decide⟩
  rw [show 14019584+134+1 = r14019719.time by rfl,h]
  exact ⟨b,n⟩

theorem one :
    Gone (355,328) 14068752 ∧ rank (pos word blank) (355,328) 14068752 = 1 ∧
    pos word blank 14068752 = (354,-356) ∧ pos word blank 14068753 = (355,-356) ∧
    (328 : Int) - (-356) = 684 := by
  obtain ⟨e,d,s,h,b,n⟩ := Loss.witness Landing.first_three s14068736 probe14068753 rfl
  refine ⟨⟨e,e.loss_iff.mpr ?_⟩,d,s,h,by decide⟩
  rw [show 14068736+16+1 = r14068753.time by rfl,h]
  exact ⟨b,n⟩

theorem two :
    Gone (357,328) 14161952 ∧ rank (pos word blank) (357,328) 14161952 = 2 ∧
    pos word blank 14161952 = (356,-358) ∧ pos word blank 14161953 = (357,-358) ∧
    (328 : Int) - (-358) = 686 := by
  obtain ⟨e,d,s,h,b,n⟩ := Loss.witness Landing.first_three s14161920 probe14161953 rfl
  refine ⟨⟨e,e.loss_iff.mpr ?_⟩,d,s,h,by decide⟩
  rw [show 14161920+32+1 = r14161953.time by rfl,h]
  exact ⟨b,n⟩

/-- The simultaneous bound is attained. Exactly these two old extremes
leave the southeast frontier at 14,019,719. -/
theorem pair (z : Cell) :
    Gone z 14019718 ↔ z = (354,329) ∨ z = (353,-355) := by
  have a := three.1
  have src := three.2.2.1
  have dst := three.2.2.2.1
  have localSite : Extreme true false (Reached word 14019718) (353,-355) :=
    (Sweep22.sound Landing.first_three s14019584 here).2
  have localLoss : Gone (353,-355) 14019718 := by
    refine ⟨localSite,localSite.loss_iff.mpr ?_⟩
    rw [show 14019718+1 = 14019719 by decide,dst]
    decide +kernel
  constructor
  · intro h
    have off : pos word blank 14019718 ≠ (354,329) := by rw [src]; decide
    rcases (a.1.all_losses off a.2 (by decide) z).mp h with eq|⟨eq,_⟩
    · exact Or.inl eq
    · exact Or.inr (eq.trans src)
  · rintro (rfl|rfl)
    · exact a
    · exact localLoss

theorem fresh :
    ¬ Reached word 14019718 (354,-355) ∧ Extreme true false (Reached word 14019719) (354,-355) := by
  have h := three.1.1.replacement three.1.2
  rw [show 14019718+1 = 14019719 by decide,three.2.2.2.1] at h
  exact h

end AtlasFrontier.SwitchGuard.Distant
