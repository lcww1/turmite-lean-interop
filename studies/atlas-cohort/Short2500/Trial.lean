import Short2500.Additional
import Short2500.SitesLRLLRLRLLRRLLRLR
import Short2000.Entrances

/-! The new period-3,400 proof discharges a previously conditional count
comparison. The offset four tests all proper divisors of eight. -/
namespace AtlasFrontier.Short2500
open Short2000.Triple Sites.LRLLRLRLLRRLLRLR
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def probe := trials[61]'(by decide)

theorem observed : probe.Observed cycle :=
  measured (v:=(-16,8)) rfl rfl exact_keys (by decide +kernel)

def added : Bound :=
  ⟨probe,word,cycle,by decide +kernel,List.getElem_mem _,observed⟩

def remaining := outstanding.filter fun t => t.rule != probe.rule

theorem update :
    probe ∈ outstanding ∧ remaining.length = 21 ∧
    ((added :: direct).map fun e => e.trial.rule).Nodup ∧
    (trials.all fun t => linked.contains t.rule ||
      t.rule == probe.rule || (remaining.map Trial.rule).contains t.rule) = true :=
  ⟨List.mem_filter.mpr ⟨List.getElem_mem _,by decide +kernel⟩,by decide +kernel⟩

theorem exact_counts (n : Nat) :
    Along cycle (-2,1) n ↔ 8 ∣ n := added.exact n

end AtlasFrontier.Short2500
