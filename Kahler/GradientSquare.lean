module

public import Kahler.LinearizedTest
public import Kahler.Energy.CoverAubinGreen
public import Kahler.CoverRicciShift
public import Kahler.CoverRicciContinuity
import Mathlib.Tactic.NormNum

/-! # Rank-one complex gradient tensors and the Ricci potential

The squared Hilbert–Schmidt norm of ∂f ⊗ ∂̄f is |∂f|⁴. The identity
uses a frame at a single point. No derivatives of the frame are taken.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian Matrix MatrixCalculus Filter
open PotentialChart (complexify)
open scoped Matrix.Norms.Operator Topology ComplexOrder

variable {ι : Type*} [Fintype ι]

theorem MixedGradient.trace_tensor_sq (v : ι → ℂ) :
    (tensor v * tensor v).trace = (mass v : ℂ) ^ 2 := by
  have eq : v ⬝ᵥ star v = (mass v : ℂ) :=
    (trace_vecMulVec v (star v)).symm.trans (trace_tensor v)
  change (vecMulVec v (star v) * vecMulVec v (star v)).trace = _
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    dotProduct_comm (star v), eq, smul_eq_mul, sq]

namespace ComplexCover.Potential
variable {κ M : Type*} [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

/-- A regular logarithmic volume gives the local primitives of Ricci,
with the negative sign fixed before choosing the chart. -/
theorem ricci_local (h : b.RegularLogVolume) : (Form.ricci b).LocallyHessian := by
  refine ⟨fun i y => -b.logVolume i y, fun i => (h i).neg, fun i y hy => ?_⟩
  have d := (b.smooth_logDet hy).congr_of_eventuallyEq (b.logVolume_germ hy)
  have lin := gram_real_linear X Y (-1) 0 d d
  simp only [neg_one_mul, zero_mul, add_zero, neg_one_smul ℝ, zero_smul,
    gram_congr X Y (b.logVolume_germ hy)] at lin
  exact lin.symm

theorem formTrace_ricci (x : M) :
    b.formTrace (Form.ricci b) x = (b.frame b x).traceRicci := by
  have h := b.traceRicci_chart b (a.point_mem x)
  rw [a.point_eq] at h
  exact h.symm

variable {f : M → ℝ} (hf : a.Twice f)
include hf

theorem gradient_tensor_sq (x : M) :
    let H := MixedGradient.tensor (ScalarHessian.grad X Y
      (complexify (f ∘ a.e (a.index x))) (a.point x))
    relativePair (b.metric (a.index x) (a.point x)) H H = b.gradEnergy f x ^ 2 := by
  let s := b.frame b x
  let F := b.pull b f x
  have h₁ : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source :=
    fun i => (hf i).of_le (by norm_num)
  have hv := (b.frame_gradient_germ b h₁ x).self_of_nhds
  have e := congrArg MixedGradient.tensor hv
  rw [MixedGradient.tensor_mulVec, (b.coordinates b x).center] at e
  obtain ⟨ha,_,hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show s.g₀ 0 = 1 from s.base] at hg
  have mass : MixedGradient.mass (ScalarHessian.grad X Y F 0) = b.gradEnergy f x :=
    (s.normSq_re F).symm.trans (b.frame_normSq_swap b h₁ x)
  dsimp only
  rw [← relativePair_change ha hg e e, relativePair, inv_one, one_mul, mul_one,
    MixedGradient.trace_tensor_sq, ← Complex.ofReal_pow, Complex.ofReal_re, mass]

end ComplexCover.Potential
end Kahler
