module

public import Kahler.RealMetricForm
public import Kahler.SpeedDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # Raising a real differential with a positive metric

The vector pairs in the second slot. On a complex chart, both the real
metric and the differential carry a factor two, so these cancel when
the index is raised.
-/

@[expose] public section
noncomputable section
namespace Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A representing vector for a real covector, with zero as the fallback
when the covector is outside the range of the metric. -/
def metricGradient (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) : E := by
  classical
  exact if h : ∃ w, B.flip w = L then h.choose else 0

variable {B : E →L[ℝ] E →L[ℝ] ℝ}

private theorem flip_injective (pos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    Function.Injective B.flip := by
  intro x y h
  by_contra ne
  apply (pos (x - y) (sub_ne_zero.mpr ne)).ne'
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h (x - y)

/-- For a positive form, any representing vector is the gradient. -/
theorem metricGradient_eq {L : E →L[ℝ] ℝ} {w : E}
    (pos : ∀ v : E, v ≠ 0 → 0 < B v v) (eq : ∀ v, B v w = L v) :
    metricGradient B L = w := by
  have hw : B.flip w = L := ContinuousLinearMap.ext eq
  have h : ∃ u, B.flip u = L := ⟨w, hw⟩
  rw [metricGradient, dite_eq_left h]
  exact flip_injective pos (h.choose_spec.trans hw.symm)

section
variable [FiniteDimensional ℝ E] (pos : ∀ v : E, v ≠ 0 → 0 < B v v)
include pos

theorem metricFlip_invertible : B.flip.IsInvertible := by
  have rank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Module.finrank_linearMap_self ℝ ℝ E).symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  have onto : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.flip.toLinearMap) rank).mp (flip_injective pos)
  exact ⟨(LinearEquiv.ofBijective B.flip.toLinearMap
    ⟨flip_injective pos, onto⟩).toContinuousLinearEquiv, rfl⟩

/-- In finite dimensions the metric gradient is obtained by inverting
the map from vectors to covectors. -/
theorem metricGradient_eq_inverse (L : E →L[ℝ] ℝ) :
    metricGradient B L = B.flip.inverse L := by
  have h : B.flip (B.flip.inverse L) = L :=
    ((metricFlip_invertible pos).inverse_apply_eq.mp rfl).symm
  exact metricGradient_eq pos (fun v => DFunLike.congr_fun h v)

theorem metricGradient_apply (L : E →L[ℝ] ℝ) (v : E) :
    B v (metricGradient B L) = L v := by
  have h : B.flip (metricGradient B L) = L :=
    ((metricFlip_invertible pos).inverse_apply_eq.mp (metricGradient_eq_inverse pos L).symm).symm
  exact DFunLike.congr_fun h v

end

namespace MatrixCalculus
open Matrix ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open ScalarHessian (grad)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse metric acts on the right of the row of ∂̄ derivatives.
The indices account for non-real off-diagonal entries of a Hermitian metric. -/
theorem metricGradient_realMetricForm {G : Matrix ι ι ℂ} {F : (ι → ℂ) → ℝ} {y : ι → ℂ}
    (hg : G.PosDef) (hf : DifferentiableAt ℝ F y) :
    metricGradient (realMetricForm G) (fderiv ℝ F y) =
      fun i => ∑ j, G⁻¹ j i * dbar (X j) (Y j) (complexify F) y := by
  have dc : DifferentiableAt ℝ (complexify F) y :=
    Complex.ofRealCLM.differentiableAt.comp y hf
  calc
    _ = star (G⁻¹ *ᵥ grad X Y (complexify F) y) := by
      apply metricGradient_eq (realMetricForm_pos hg)
      intro v
      rw [realMetricForm_apply, fderiv_real_apply hf, star_star, mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'), one_mulVec]
    _ = _ := by
      rw [star_mulVec, hg.inv.isHermitian.eq]
      funext i
      rw [vecMul_apply, dotProduct_comm, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ScalarHessian.dbar_real _ _ dc
        (Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _)]
      rfl

end MatrixCalculus
end Kahler
