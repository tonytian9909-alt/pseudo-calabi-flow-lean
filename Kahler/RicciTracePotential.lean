module

public import Kahler.CoverRicciShift
public import Kahler.RelativeDensity
import Mathlib.Tactic.NormNum

/-! # Real chart potentials for a metric and its Ricci trace

The metric only requires a twice differentiable perturbation. A fixed
C⁴ background gives two derivatives of its real logarithmic volume.
The trace identity uses no evolution equation or choice of mean.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus ComplexHessian ComplexCoordinates Set
open PotentialChart (complexify)
open scoped Matrix.Norms.Operator ComplexOrder Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)
  {i : κ} {y : ι → ℂ} {f : X → ℝ}

theorem logVolume_twice_at (hy : y ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (b.logVolume i) y :=
  Complex.reCLM.contDiff.contDiffAt.comp y
    ((b.smooth_logDet hy).congr_of_eventuallyEq (b.logVolume_germ hy))

theorem total_gram_twice (hf : a.Twice f) (hy : y ∈ (a.e i).source) :
    gram ComplexCoordinates.X Y (complexify ((f ∘ a.e i) + b.v i)) y = b.metric i y + a.hessian f i y := by
  have h := gram_real_linear ComplexCoordinates.X Y 1 1
    ((PotentialChart.smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy))
    ((b.smooth_at hy).of_le (by norm_num))
  simp only [one_mul, one_smul] at h
  rw [add_comm (b.metric i y)]
  exact h

theorem adjusted_gram_twice (hf : a.Twice f) (hy : y ∈ (a.e i).source) :
    gram ComplexCoordinates.X Y (complexify (-b.logVolume i - (f ∘ a.e i))) y =
      b.chartRicci i y - a.hessian f i y := by
  have h := gram_real_linear ComplexCoordinates.X Y (-1) (-1)
    ((b.smooth_logDet hy).congr_of_eventuallyEq (b.logVolume_germ hy))
    ((PotentialChart.smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy))
  simp only [neg_one_mul, neg_one_smul, gram_congr ComplexCoordinates.X Y (b.logVolume_germ hy)] at h
  simp only [sub_eq_add_neg]
  exact h

theorem adjusted_trace (hf : a.Twice f) (hy : y ∈ (a.e i).source) (G : Matrix ι ι ℂ) :
    relativeReal G (gram ComplexCoordinates.X Y (complexify (-b.logVolume i - (f ∘ a.e i))) y) =
      relativeReal G (b.chartRicci i y) - relativeReal G (a.hessian f i y) := by
  rw [b.adjusted_gram_twice hf hy,relativeReal_sub]

end Kahler.ComplexCover.Potential
