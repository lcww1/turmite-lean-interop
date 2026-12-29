import Cohort.Adapter
/-! A rigid control outside the 3,171 flexible rows.
The blank walk to the proposed cut is checked here in the kernel.
A triple spelling permits 33 raw visits without wrapping the large alphabet.
Only positions and visit counts pass to the root. -/
namespace AtlasCohort.Control
open TurmiteInterop TurmiteInterop.Itinerary
open TurmiteLean.Highways (PrefixCertificate.Pattern)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def root : TurmiteLean.Highways.Word := turnWord! "LLRLRRLRLRRRLR"
def pattern : TurmiteLean.Highways.PrefixCertificate.Pattern :=
  ⟨TurmiteLean.Highways.Short.power root 3 (by decide), 2419, 196, (-2,-2)⟩

theorem accepted : TurmiteLean.Highways.PackedReplay.accepts pattern = true := by decide +kernel
theorem east : TurmiteLean.Highways.PackedReplay.primitive pattern = true := by decide +kernel

def entry : TurmiteLean.Highways.Atlas.Entry :=
  let ok := TurmiteLean.Highways.PackedReplay.checked accepted
  ⟨pattern, ok, TurmiteLean.Highways.PrefixCertificate.period_dvd ok
    (TurmiteLean.Highways.PackedReplay.primitiveX accepted east)⟩

def family : Family := ⟨entry,2,(-13,-6),by decide +kernel⟩
def projection : Projection := ⟨family,root,[],3,by decide,rfl⟩
def row := projection.row

theorem geometry : row.Geometry := projection.geometry

theorem rigid :
    ∃ K, ∀ r, Valid row.ant r → Follows row.ant blank r →
      Repeats row.ant r K 196 (-2,-2) ∧
      LeastLag (ObsPeriod (machine row.ant 13) (encode r 13)) 196 := by
  obtain ⟨h,hp,hv,visits⟩ := geometry
  obtain ⟨K,c⟩ := h.clear_exists
  have no : ¬ h.Flexible K := by
    rw [h.rotation_iff (fun _ _ _ => rfl) (visits K c)]
    decide
  refine ⟨K,?_⟩
  change h.p = 196 at hp
  change h.v = (-2,-2) at hv
  rw [← hp,← hv]
  exact fun r ok same => ⟨h.uniform c no ok same, h.least_rigid rfl c no ok same⟩

end AtlasCohort.Control
