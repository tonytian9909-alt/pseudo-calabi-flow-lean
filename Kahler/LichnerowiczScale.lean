module

public import Kahler.LichnerowiczEnergy
import Mathlib.Tactic.Ring

/-! # Scaling the Dirichlet and Lichnerowicz energies

Use the same normal chart before and after scaling a real test.
The homogeneity of both energies is pointwise. No integral identity,
boundary condition or regularity beyond that of the test is required.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory ComplexHessian

/-- Multiplication by a real scalar commutes with a complex derivative.
The identity for Fréchet derivatives also covers the zero scalar. -/
theorem ComplexHessian.dz_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E) (t : ℝ) (f : E → ℂ) : dz X Y (t • f) = t • dz X Y f := by
  funext z
  simp [dz, fderiv_const_smul_field, Complex.real_smul]
  ring

theorem NormalPair.pureEnergy_eq_zero_iff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (s : NormalPair ι E) (f : E → ℂ) :
    s.pureEnergy f = 0 ↔ ∀ i k, dz (s.X k) (s.Y k) (s.component f i) s.x = 0 := by
  rw [pureEnergy, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

omit [DecidableEq ι] in
theorem Test4.scale_val (v : a.Test4) (t : ℝ) (x : M) :
    (t • v).val x = t * v.val x := rfl

namespace Potential
variable (b : a.Potential)

theorem pull_smul (u : a.Potential) (f : M → ℝ) (t : ℝ) (x : M) :
    b.pull u (t • f) x = t • b.pull u f x := by
  funext z
  simp only [pull, PotentialChart.complexify, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.real_smul]

theorem gradEnergy_smul (f : M → ℝ) (t : ℝ) (x : M) :
    b.gradEnergy (t • f) x = t ^ 2 * b.gradEnergy f x := by
  simp only [gradEnergy, b.pull_smul, NormalPair.movingPairing, Wedge.metric,
    ScalarHessian.grad, dz_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pureHessian_smul (f : M → ℝ) (t : ℝ) (x : M) :
    b.pureHessian (t • f) x = t ^ 2 * b.pureHessian f x := by
  simp only [pureHessian, b.pull_smul, NormalPair.pureEnergy, NormalPair.component, dz_smul,
    Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (v : a.Test4) (t : ℝ)

theorem mean_scale :
    (∫ x, (t • v).val x ∂b.probability ν) = t * ∫ x, v.val x ∂b.probability ν := by
  simp only [Test4.scale_val, integral_const_mul]

theorem dirichlet_scale :
    b.dirichlet ν (t • v).val = t ^ 2 * b.dirichlet ν v.val := by
  change b.dirichlet ν (t • v.val) = _
  simp only [dirichlet, b.gradEnergy_smul, integral_const_mul]

theorem lichnerowiczEnergy_scale :
    b.lichnerowiczEnergy ν (t • v).val = t ^ 2 * b.lichnerowiczEnergy ν v.val := by
  change b.lichnerowiczEnergy ν (t • v.val) = _
  simp only [lichnerowiczEnergy, b.pureHessian_smul, integral_const_mul]

/-- The pure Hessian is a continuous, nonnegative sum of squares.
Full support of the probability measure upgrades vanishing to every point. -/
theorem lichnerowiczEnergy_eq_zero_iff [CompactSpace M] [Nonempty M] :
    b.lichnerowiczEnergy ν v.val = 0 ↔ ∀ x, b.pureHessian v.val x = 0 := by
  have c := b.continuous_pureHessian v
  rw [lichnerowiczEnergy, integral_eq_zero_iff_of_nonneg (b.pureHessian_nonneg v.val)
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    c.ae_eq_iff_eq _ continuous_zero]
  exact funext_iff

end Potential
end ComplexCover
end Kahler
