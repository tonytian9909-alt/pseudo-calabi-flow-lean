module

public import PCF.W1pEstimate.Static.GradientPotential
public import Kahler.ScalarPairing
import Mathlib.Tactic.Ring

/-! # The two drift pairings from the potential and log density

Both come from H+F. The background pairing appears in the pressure
error flux and the moving squared norm is used in its Gram estimate.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential.GradientWeight
open Kahler MeasureTheory ScalarHessian
open scoped RealInnerProductSpace Topology ComplexConjugate

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : GradientWeight) (s : NormalPair ι E)

theorem background_drift :
    let A := 2*(s.phi s.x).re - b.lam
    let B := 1 + 2*b.δ*(s.F s.x).re
    s.normalPairing (b.exponent s + s.F) s.phi =
      A*s.normalPairing s.phi s.phi + B*s.normalPairing s.F s.phi := by
  have hd (i : ι) : s.component (b.exponent s + s.F) i s.x = _ := b.dz_drift s i
  simp only [NormalPair.normalPairing, hd, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem moving_drift :
    let A := 2*(s.phi s.x).re - b.lam
    let B := 1 + 2*b.δ*(s.F s.x).re
    s.movingPairing (b.exponent s + s.F) (b.exponent s + s.F) =
      A^2*s.movingPairing s.phi s.phi + B^2*s.movingPairing s.F s.F +
      2*A*B*s.movingPairing s.F s.phi := by
  dsimp only
  simp only [NormalPair.movingPairing, Wedge.metric, b.dz_drift, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change s.w i * _ = _ + _ + 2 * _ * _ *
    (s.w i * ⟪s.component s.F i s.x, s.component s.phi i s.x⟫)
  simp only [grad, NormalPair.component]
  rw [real_inner_comm (ComplexHessian.dz _ _ s.phi _)
    (ComplexHessian.dz _ _ s.F _)]
  ring

theorem smooth_test (K : ℝ) : ContDiffAt ℝ 2 (b.test s K) s.x :=
  (b.smooth_exponent s).cexp.mul
    ((s.smooth_normSq (s.smooth_phi.of_le (by norm_num))).add contDiffAt_const)

theorem real_test (K : ℝ) : ∀ᶠ y in 𝓝 s.x, conj (b.test s K y) = b.test s K y := by
  filter_upwards [b.real_exponent s, s.real_normSq s.phi] with y h hy
  rw [test, map_mul, ← Complex.exp_conj, h, map_add, hy, Complex.conj_ofReal]

end PCF.ContinuationEstimates.Static.Potential.GradientWeight
