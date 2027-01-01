module

public import Kahler.AtlasScalar
public import Kahler.PotentialGreen

/-! # Continuous traces and gradient pairings on a potential atlas

Only scalar contractions must be continuous. Both sides use the
same change of scalar derivatives as the weighted Green identities.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus RealFlux PotentialChart MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ComplexConjugate

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ M V : Type*} [Fintype κ] [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}
  {f u : M → ℝ} {F U : M → E → ℂ}
  {a : PotentialAtlas κ μ ν s} {q : M → E → M}

theorem PotentialChart.smooth_inv_base (c : PotentialChart μ ν s χ) (y : V) (hy : y ∈ c.U) :
    ContDiffAt ℝ 2 (fun z => (c.g₀ z)⁻¹) y := by
  have hg : ContDiffAt ℝ 2 c.g₀ y :=
    contDiff_gram c.X c.Y ((smooth_complexify c.baseSmooth).contDiffAt
      (c.isOpen.mem_nhds hy)) (by norm_num)
  apply contDiff_inv hg
  let m := c.change y hy
  apply (MetricChange.of_metric m.unit m.background).target_unit
  simp [NormalPair.g₀, (s (c.param y)).base]

namespace PotentialAtlas.Scalar

theorem realTest (hf : a.Scalar f F) (hu : a.Scalar u U)
    (df : ∀ x, DifferentiableAt ℝ (F x) (s x).x)
    (rf : ∀ x, ∀ᶠ z in 𝓝 (s x).x, conj (F x z) = F x z) :
    a.RealTest f u F U :=
  ⟨hf.smooth, fun i => (hu.smooth i).of_le (by norm_num), hf.transforms hu, df, rf⟩

/-- The forward trace tr(g₀⁻¹g) computed without differentiating
eigenvalues or choosing continuous eigenvectors. -/
theorem forward_trace (cut : a.Cutoffs q) : Continuous (fun x => Wedge.trace (s x).a) := by
  refine a.continuous_of_sections cut.sections fun i y hy => ?_
  let c := a.chart i
  have hg : ContDiffAt ℝ 2 c.g y :=
    contDiff_gram c.X c.Y ((smooth_complexify c.smooth).contDiffAt
      (c.isOpen.mem_nhds hy)) (by norm_num)
  refine ((continuousAt_trace_re ((c.smooth_inv_base y hy).continuousAt.mul
    hg.continuousAt)).congr ?_).continuousWithinAt
  filter_upwards [c.isOpen.mem_nhds hy] with z hz
  let m := c.change z hz
  let r := s (c.param z)
  change ((c.g₀ z)⁻¹ * c.g z).trace.re = Wedge.trace r.a
  refine (congrArg Complex.re (relative_trace_change m.unit m.background m.metric)).trans ?_
  change ((r.g₀ r.x)⁻¹ * r.g r.x).trace.re = Wedge.trace r.a
  simp [NormalPair.g₀, NormalPair.g, r.base, r.diag, weights, Wedge.trace]

theorem inverse_trace (cut : a.Cutoffs q) : Continuous (fun x => Wedge.trace (s x).w) := by
  have h := a.continuous_of_sections cut.sections fun i => (a.chart i).continuousOn_traces.1
  simpa only [NormalPair.value, Complex.ofReal_re] using h

end PotentialAtlas.Scalar
end Kahler
