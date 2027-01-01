module

public import Kahler.PositiveFamily
public import Kahler.ChartHessianField
public import Kahler.FamilyOfCharts
public import Kahler.HolderSpaces.LittleSuperposition
import Kahler.SmoothJet

/-! # Smooth dependence of the relative log density in little Hölder norm

The metric depends affinely on the strong coordinate. On each compact
patch use smooth substitution in the open slit domain and then combine
the actual local log ratios by a fixed partition of unity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Little Filter ComplexHessian MatrixCalculus
open scoped ContDiff Topology ComplexOrder Matrix.Norms.Operator

variable {I κ X E F : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MetricSpace X]
  [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) (b : a.Potential)

def Potential.positiveDomain (ι : E →L[ℝ] F) (r : Realization X F) : Set E :=
  {u | ∀ i y, y ∈ (a.e i).source →
    (b.metric i y + a.hessian (fun x => r.ev x (ι u)) i y).PosDef}

namespace Coordinates
variable {b} {i : κ}
include c

theorem open_positiveDomain (b : a.Potential) : IsOpen (b.positiveDomain ι r) :=
  b.isOpen_positiveFamily _ c.regular (fun _ u _ hz => (c.chartHessian u hz).value)

theorem densityField (b : a.Potential) {D : Set (I → ℂ)} [CompactSpace ↥D]
    (src : D ⊆ (a.e i).source) :
    ∃ g : E → Space r.β ↥D ℝ, ContDiffOn ℝ ∞ g (b.positiveDomain ι r) ∧
      ∀ u ∈ b.positiveDomain ι r, ∀ z : D,
        Little.ev z (g u) = b.relativeDensity (fun x => r.ev x (ι u)) (a.e i z) := by
  obtain ⟨G,cg,e⟩ := c.metricField src b
  let L := fun M : Matrix I I ℂ => (Complex.log M.det).re
  let S := {M : Matrix I I ℂ | M.det ∈ Complex.slitPlane}
  have op : IsOpen S := Complex.isOpen_slitPlane.preimage continuous_id.matrix_det
  have sm : ContDiffOn ℝ ∞ L S := fun M h =>
    (Complex.reCLM.contDiff.contDiffAt.comp M
      (contDiff_logDet (g := id) contDiffAt_id h)).contDiffWithinAt
  have slit (u) (hu : u ∈ b.positiveDomain ι r) (z : D) : Little.ev z (G u) ∈ S := by
    rw [e]
    exact Complex.mem_slitPlane_iff.mpr (.inl
      (Complex.pos_iff.mp (hu i _ (src z.property)).det_pos).1)
  have cb : ContDiffOn ℝ 1 (L ∘ b.metric i) (a.e i).source := fun z hz =>
    (Complex.reCLM.contDiff.contDiffAt.comp z ((b.smooth_logDet hz).of_le one_le_two)).contDiffWithinAt
  let B := Jet.field r.pos r.lt (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥D))
    (a.e i).open_source src cb
  refine ⟨fun u => Little.subst L (G u) - B, ?_, fun u hu z => ?_⟩
  · exact fun u hu => (((smoothAt_subst op sm _ (slit u hu)).comp u cg.contDiffAt).sub
      contDiffAt_const).contDiffWithinAt
  · rw [map_sub, subst_apply op sm (slit u hu), e,
      b.relativeDensity_eq (c.regular u) hu (src z.property)]
    rfl

theorem densityFamily (b : a.Potential) (lip : ∀ i, ChartBiLip (a.e i)) :
    ∃ T : E → F, ContDiffOn ℝ ∞ T (b.positiveDomain ι r) ∧ ∀ u ∈ b.positiveDomain ι r, ∀ x,
      r.ev x (T u) = b.relativeDensity (fun y => r.ev y (ι u)) x :=
  c.pieces.smoothFamily r lip _ (fun _ _ _ src => c.densityField b src)

end Coordinates
end Kahler.ComplexCover
