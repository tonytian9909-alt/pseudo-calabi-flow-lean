module

public import Kahler.GradientPrimitive
public import Kahler.HolomorphicField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recovering a real potential from a holomorphic vector field

Subtracting the field applied to the local Kähler potential leaves
a scalar with antiholomorphic derivative equal to the error in the
metric dual. A holomorphic remainder thus identifies the gradient
without differentiating a sequence of convergent functions.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder ComplexConjugate Matrix.Norms.Operator ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {i : κ} {z : ι → ℂ} {u : M → ℝ}
local notation "W" => (ι → ℂ)

namespace HolomorphicField
variable (Z : a.HolomorphicField) (k : a.Potential)

def contraction (i : κ) (z : W) : ℂ :=
  Z.field i z ⬝ᵥ ScalarHessian.grad X Y (k.localPotential i) z

def residual (u : M → ℝ) (i : κ) :=
  complexify (u ∘ a.e i) - Z.contraction k i

theorem contraction_smooth (hk : k.Smooth) (hi : z ∈ (a.e i).source) :
    ContDiffAt ℝ ∞ (Z.contraction k i) z := by
  have dp := (smooth_complexify (hk i)).contDiffAt ((a.e i).open_source.mem_nhds hi)
  refine ContDiffAt.sum fun j _ => ?_
  exact (contDiffAt_pi.mp ((Z.smooth i z hi).restrict_scalars ℝ) j).mul
    (contDiff_dz _ _ dp (by simp))

theorem residual_smooth (hk : k.Smooth) (hu : a.Twice u) (hi : z ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (Z.residual k u i) z :=
  ((smooth_complexify (hu i)).contDiffAt ((a.e i).open_source.mem_nhds hi)).sub
    ((Z.contraction_smooth k hk hi).of_le (by simp))

theorem dbar_residual (hk : k.Smooth) (hu : a.Twice u) (hi : z ∈ (a.e i).source) (j : ι) :
    dbar (X j) (Y j) (Z.residual k u i) z =
      star (ScalarHessian.grad X Y (complexify (u ∘ a.e i)) z) j -
        (Z.field i z ᵥ* k.metric i z) j := by
  have d := ((smooth_complexify (hu i)).contDiffAt
    ((a.e i).open_source.mem_nhds hi)).differentiableAt (by norm_num)
  have e := (Z.contraction_smooth k hk hi).differentiableAt (by simp)
  have b : dbar (X j) (Y j) (Z.contraction k i) z = (Z.field i z ᵥ* k.metric i z) j :=
    dbar_vector_potential ((Z.smooth i z hi).differentiableAt (by simp))
      ((k.smooth_at hi).of_le (by norm_num)) j
  rw [← b, Pi.star_apply, Complex.star_def, ScalarHessian.grad,
    ← ScalarHessian.dbar_real _ _ d (Eventually.of_forall fun _ => Complex.conj_ofReal _)]
  exact dbar_sub _ _ d e

theorem gradient_eq_of_holomorphic_residual (hk : k.Smooth) (hu : a.Twice u)
    (hi : z ∈ (a.e i).source) (h : DifferentiableAt ℂ (Z.residual k u i) z) :
    k.chartMetricGradient u i z = Z.field i z := by
  apply (k.dual_chartMetricGradient_iff hu hi _).mp
  funext j
  have eq := dbar_holomorphic h j
  rw [Z.dbar_residual k hk hu hi, sub_eq_zero] at eq
  exact eq.symm

private theorem component (v : W) (A : Matrix ι ι ℂ) (j : ι) :
    ‖(v ᵥ* A) j‖ ≤ Fintype.card ι * (‖v‖ * ‖A‖) := by
  rw [vecMul, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    (norm_mul (v p) (A p j)).trans_le (mul_le_mul (norm_le_pi_norm v p)
      (A.norm_apply_le_linfty_opNorm p j) (norm_nonneg _) (norm_nonneg _)))

/-- Changing the metric introduces a second error involving only the
fixed field. In particular, no uniform bound on the test gradient
is needed for the residual estimate. -/
theorem dbarMass_residual (hk : k.Smooth) (b : a.Potential) (hu : a.Twice u)
    (hi : z ∈ (a.e i).source) {C : ℝ} (hb : ‖b.metric i z‖ ≤ C)
    (hZ : ‖Z.field i z‖ ≤ C) :
    dbarMass (Z.residual k u i) z ≤
      Fintype.card ι * (2 * (Fintype.card ι * C)^2) *
        (‖b.chartMetricGradient u i z - Z.field i z‖^2 + ‖b.metric i z - k.metric i z‖^2) := by
  let v := b.chartMetricGradient u i z
  let w := Z.field i z
  let A := b.metric i z
  let B := k.metric i z
  let D : ℝ := Fintype.card ι * C
  have bd (j : ι) : ‖dbar (X j) (Y j) (Z.residual k u i) z‖ ≤
      D * ‖v - w‖ + D * ‖A - B‖ := by
    rw [Z.dbar_residual k hk hu hi, ← (b.dual_chartMetricGradient_iff hu hi v).mpr rfl]
    have eq : (v ᵥ* A) j - (w ᵥ* B) j =
        ((v - w) ᵥ* A) j + (w ᵥ* (A - B)) j := by
      rw [sub_vecMul, vecMul_sub]
      simp [sub_add_sub_cancel]
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add ((component _ _ _).trans ?_)
      ((component _ _ _).trans ?_))
    · unfold D
      rw [mul_comm ‖v - w‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        (Nat.cast_nonneg _)
    · unfold D
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
        (Nat.cast_nonneg _)
  rw [dbarMass, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (bd j) 2).trans ?_
  change _ ≤ 2 * D^2 * (‖v-w‖^2 + ‖A-B‖^2)
  linarith only [sq_nonneg (D * ‖v-w‖ - D * ‖A-B‖)]

end HolomorphicField
end Kahler.ComplexCover
