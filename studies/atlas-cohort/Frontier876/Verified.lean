import Frontier876.Examples
import Frontier876.Audit
import Frontier876.Bind01
import Frontier876.Bind02
import Frontier876.Bind03
import Frontier876.Bind04
import Frontier876.Bind05
import Frontier876.Bind06
import Frontier876.Bind07
import Frontier876.Bind08
import Frontier876.Bind09
import Frontier876.Bind10
import Frontier876.Bind11
import Frontier876.Bind12
import Frontier876.Bind13
import Frontier876.Bind14
import Frontier876.Bind15

namespace AtlasFrontier.Short.Through876
set_option maxRecDepth 65536

private theorem cons {a : Log} {l : List Log} (h : Indexed a) (t : ∀ r ∈ l, Indexed r) :
    ∀ r ∈ a::l, Indexed r := by
  intro r hr
  rcases List.mem_cons.mp hr with p|p
  · exact p.symm ▸ h
  · exact t r p

theorem indexed_logs : ∀ r ∈ logs, Indexed r :=
  cons RunLLLLLLLLLLLLRLRR.indexed <|
    cons RunLLLLLLLRRLLRRLLR.indexed <|
    cons RunLLLLRLLRRLLLRLRL.indexed <|
    cons RunLLLLRLLRRLLRLRLR.indexed <|
    cons RunLLLLRRLLRLRRRRLL.indexed <|
    cons RunLLLLRRRLLRRLRLLR.indexed <|
    cons RunLLLRLLLLRRLRLRRL.indexed <|
    cons RunLLLRLLRRLRLLRLRL.indexed <|
    cons RunLLLRLRRLRLRLLLLR.indexed <|
    cons RunLLLRRLLLRLRR.indexed <|
    cons RunLLLRRLRLRRRLLLRL.indexed <|
    cons RunLLLRRRLLRLRLRLLL.indexed <|
    cons RunLLLRRRLLRRRRLRRR.indexed <|
    cons RunLLRLLLRRLLLRLLRL.indexed <|
    cons RunLLRLRLLLLRLRRLRL.indexed <|
    cons RunLLRLRLLLRRRRLRRL.indexed <|
    cons RunLLRLRLLLRRRRLRRR.indexed <|
    cons RunLLRLRLRLLLRLRLLL.indexed <|
    cons RunLLRLRRLLRLLLRRLL.indexed <|
    cons RunLLRLRRRLRRLLLLLR.indexed <|
    cons RunLLRRLRLRLRLLRRLL.indexed <|
    cons RunLLRRRLLLRLRRRLLL.indexed <|
    cons RunLLRRRLLRLLRLLLLL.indexed <|
    cons RunLRLLLLRLLRRRLRLL.indexed <|
    cons RunLRLLRLLLRLLR.indexed <|
    cons RunLRLLRRLRRRRL.indexed <|
    cons RunLRLLRRLRRRRLLRRL.indexed <|
    cons RunLRLLRRLRRRRLLRRR.indexed <|
    cons RunLRLLRRLRRRRRLLRL.indexed <|
    cons RunLRLLRRLRRRRRLRLL.indexed <|
    cons RunLRLLRRLRRRRRLRLR.indexed <|
    cons RunLRLLRRLRRRRRLRRL.indexed <|
    cons RunLRLLRRLRRRRRLRRR.indexed <|
    cons RunLRLLRRLRRRRRRLLL.indexed <|
    cons RunLRLLRRLRRRRRRLLR.indexed <|
    cons RunLRLLRRLRRRRRRLRL.indexed <|
    cons RunLRLLRRLRRRRRRLRR.indexed <|
    cons RunLRLLRRLRRRRRRRLR.indexed <|
    cons RunLRLLRRLRRRRRRRRR.indexed <|
    cons RunLRLRLLLRRRLLLLRR.indexed <|
    cons RunLRLRRLRLRLRLRLLR.indexed <|
    cons RunLRLRRRLLLRRRLLRL.indexed <|
    cons RunLRLRRRRLLLLRLRRR.indexed <|
    cons RunLRLRRRRLRRRLRLLL.indexed <|
    cons RunLRRRRLRRLRRLRLLR.indexed <|
    fun _ h => False.elim (List.not_mem_nil h)

/-- A source reused several times contributes just once for that word. -/
theorem distinct_sources :
    (logs.map (fun l => (l.blocks.map Translation.earlier).eraseDups.length)).sum = 980 := by
  have eq : logs.map (fun l => (l.blocks.map Translation.earlier).eraseDups.length) =
      logs.map (fun l => l.track.sources) :=
    List.map_congr_left (fun l h => (indexed_logs l h).sources)
  rw [eq]
  decide +kernel

end AtlasFrontier.Short.Through876
