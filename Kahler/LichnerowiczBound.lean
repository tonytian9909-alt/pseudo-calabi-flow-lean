module

public import Kahler.LichnerowiczEnergy
public import Kahler.FormGradientBound
public import Kahler.CoverEnergy
public import Kahler.UpperClassical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second-order bounds for Lichnerowicz tests

In normal coordinates the real metric is twice the identity. Thus
the squared norm of a real Hessian has a factor 1/4 on the sum of
the squares of all its entries. The pure and mixed complex Hessians
control all four real blocks, including the off-diagonal derivatives.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory ComplexHessian ComplexCoordinates
open PotentialChart (complexify)

/-- A two-direction identity independent of the metric. The directions
do not need to be orthogonal or distinct. -/
theorem ComplexHessian.second_blocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) (U V W Z : E) :
    let H := fderiv ℝ (fderiv ℝ f) x
    ((H W U)^2 + (H W V)^2 + (H Z U)^2 + (H Z V)^2) / 4 =
      2 * (‖dz W Z (dz U V (complexify f)) x‖^2 +
           ‖dbar W Z (dz U V (complexify f)) x‖^2) := by
  have e : dz U V (complexify f) = dbar U (-V) (complexify f) := by
    funext y
    simp only [dz, dbar, map_neg, mul_neg, sub_eq_add_neg]
  dsimp only
  rw [e, dz]
  conv_rhs => arg 2; arg 2; rw [dbar]
  rw [fderiv_dbar_real h, fderiv_dbar_real h]
  simp only [map_neg, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

namespace ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f : M → ℝ}

/-- All real second derivatives in the normal chart, with the two
inverse metric factors evaluated at the center. -/
def normalHessianSq (f : M → ℝ) (x : M) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ (f ∘ b.param b x)) 0
  ∑ i, ∑ k, ((H (X k) (X i))^2 + (H (X k) (Y i))^2 +
    (H (Y k) (X i))^2 + (H (Y k) (Y i))^2) / 4

theorem normalHessianSq_eq (hf : a.Twice f) (x : M) :
    b.normalHessianSq f x = 2 * (b.pureHessian f x + b.hessianPair f f x) := by
  have h : ContDiffAt ℝ 2 (f ∘ b.param b x) 0 :=
    ((hf (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
      (b.param_mem b x).self_of_nhds)).comp 0
        (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le (by norm_num))
  rw [← b.frame_mixedEnergy hf]
  simp only [normalHessianSq, pureHessian, NormalPair.pureEnergy, NormalPair.mixedEnergy,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact second_blocks h (X i) (Y i) (X k) (Y k)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (v : a.Test4) {A : ℝ}
include w

/-- The same Ricci constant works before normalizing the test. -/
theorem laplacian_lichnerowicz_bound
    (ric : ∀ x, Real.sqrt ((Form.ricci b).contraction (Form.ricci b) b x) ≤ A) :
    |(∫ x, (b.laplacian v.val x)^2 ∂b.probability ν) - b.lichnerowiczEnergy ν v.val| ≤
      A * b.dirichlet ν v.val := by
  rw [b.lichnerowicz_formula w ν v, sub_sub_cancel]
  exact b.integral_formGradient_abs_le ν _ (Test4.twice v) ric

theorem mixed_hessian_lichnerowicz_bound
    (ric : ∀ x, Real.sqrt ((Form.ricci b).contraction (Form.ricci b) b x) ≤ A)
    (unit : b.dirichlet ν v.val = 1) (low : b.lichnerowiczEnergy ν v.val ≤ 1) :
    (∫ x, b.hessianPair v.val v.val x ∂b.probability ν) ≤ 1 + A := by
  have h := (abs_le.mp (b.laplacian_lichnerowicz_bound w ν v ric)).2
  rw [unit, mul_one] at h
  have e : (∫ x, b.hessianPair v.val v.val x ∂b.probability ν) =
      ∫ x, (b.laplacian v.val x)^2 ∂b.probability ν := by
    rw [probability, integral_smul_measure, integral_smul_measure, b.integral_hessian_sq w ν v.property]
  rw [e]
  linarith only [h, low]

theorem integral_normalHessianSq :
    (∫ x, b.normalHessianSq v.val x ∂b.probability ν) =
      2 * (b.lichnerowiczEnergy ν v.val +
        ∫ x, (b.laplacian v.val x)^2 ∂b.probability ν) := by
  have int {g : M → ℝ} (h : Continuous g) : Integrable g (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [b.normalHessianSq_eq (Test4.twice v)]
  rw [integral_const_mul, integral_add (int (b.continuous_pureHessian v))
    (int (b.continuous_hessianPair v v))]
  unfold lichnerowiczEnergy
  simp only [probability, integral_smul_measure, b.integral_hessian_sq w ν v.property]

/-- The Poincaré constant is chosen once before the metric and the test.
The gradient normalization uses the complex gradient. In the real energy
this contributes 2, and the two Hessian blocks together cost at most
4 + 2A. Only an upper bound on the log volume ratio enters. -/
theorem lichnerowicz_unit_bound
    (hp : UniformMovingPoincare (b.energyFamily w ν)) (B : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {u : a.Potential} {φ : M → ℝ}, b.Represents u φ →
      (∀ x, b.ratio u x ≤ B) → ∀ {A : ℝ},
      (∀ x, Real.sqrt ((Form.ricci u).contraction (Form.ricci u) u x) ≤ A) →
      ∀ v : a.Test4, (∫ x, v.val x ∂u.probability ν) = 0 →
      u.dirichlet ν v.val = 1 → u.lichnerowiczEnergy ν v.val ≤ 1 →
      (∫ x, v.val x ^ 2 ∂u.probability ν) + 2 * u.dirichlet ν v.val +
        (∫ x, u.normalHessianSq v.val x ∂u.probability ν) ≤ P + 6 + 2 * A := by
  obtain ⟨P, p, pi⟩ := hp.bounded B
  refine ⟨P, p, ?_⟩
  intro u φ rep cap A ric v mean unit low
  have vol : (b.energyFamily w ν rep.member).volume = u.probability ν :=
    b.energy_volume w ν rep.member
  have h1 (i) : ContDiffOn ℝ 1 (v.val ∘ a.e i) (a.e i).source :=
    (v.property i).of_le (by norm_num)
  have adm : (b.energyFamily w ν rep.member).Admissible v.val :=
    ⟨h1, a.continuous_test (Test4.twice v),
      ((u.continuous_length h1).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)⟩
  have sq := (pi rep.member cap).centered adm (vol.symm ▸ mean)
  rw [MovingSlice.energy, vol] at sq
  change _ ≤ P * ∫ x, u.length v.val x ^ 2 ∂u.probability ν at sq
  simp_rw [u.length_energy] at sq
  rw [← dirichlet, unit, mul_one] at sq
  have h := (abs_le.mp (u.laplacian_lichnerowicz_bound w ν v ric)).2
  rw [unit, mul_one] at h
  rw [unit, u.integral_normalHessianSq w ν v]
  linarith only [h, low, sq]

end ComplexCover.Potential
end Kahler
