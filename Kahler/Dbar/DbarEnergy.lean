module

public import Kahler.SpeedDual
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

/-! # Weighted energy of coefficients in a coordinate chart

The components of the (0,1)-form need only be locally integrable.
The inverse metric is continuous on the domain, and a single
integrable majorant suffices for the weighted squared norm.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)}
  {ν : Measure (ι → ℂ)} {P Ψ M : (ι → ℂ) → ℝ} {G : (ι → ℂ) → ι → ℂ}

/-- Conjugating the coefficients converts a (0,1)-covector to the
index convention of the complex Hessian. -/
noncomputable def formEnergy (P : (ι → ℂ) → ℝ) (G : (ι → ℂ) → ι → ℂ) (y : ι → ℂ) : ℝ :=
  dbarSquare (gram X Y (complexify P) y) (G y)

theorem formEnergy_nonneg {y : ι → ℂ} (pos : (gram X Y (complexify P) y).PosDef)
    (G : (ι → ℂ) → ι → ℂ) : 0 ≤ formEnergy P G y :=
  tensor_trace_nonneg pos _

theorem formEnergy_aestronglyMeasurable (op : IsOpen U) (smooth : ContDiffOn ℝ 2 P U)
    (pos : ∀ y ∈ U, (gram X Y (complexify P) y).PosDef)
    (gm : ∀ j, AEStronglyMeasurable (fun y => G y j) (ν.restrict U)) :
    AEStronglyMeasurable (formEnergy P G) (ν.restrict U) := by
  have inv (i j : ι) : ContinuousOn (fun y => (gram X Y (complexify P) y)⁻¹ i j) U := by
    intro y hy
    have d := contDiff_gram X Y ((smooth_complexify smooth).contDiffAt
      (op.mem_nhds hy)) (m := 0) (by norm_num)
    have h := contDiff_inv d (isUnit_iff_ne_zero.mpr (pos y hy).det_pos.ne')
    exact (contDiffAt_entries.mp h i j).continuousAt.continuousWithinAt
  unfold formEnergy dbarSquare
  apply Complex.continuous_re.comp_aestronglyMeasurable
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MixedGradient.tensor,
    Matrix.of_apply, Pi.star_apply, Complex.star_def, starRingEnd_self_apply]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact ((Complex.continuous_conj.comp_aestronglyMeasurable (gm i)).mul (gm j)).mul
    ((inv j i).aestronglyMeasurable op.measurableSet)

/-- Integrability for a weighted form, valid for any Borel measure. -/
theorem formEnergy_integrable (op : IsOpen U) (smooth : ContDiffOn ℝ 2 P U)
    (pos : ∀ y ∈ U, (gram X Y (complexify P) y).PosDef)
    (reg : AEStronglyMeasurable Ψ (ν.restrict U)) (gi : ∀ j, LocallyIntegrableOn (fun y => G y j) U ν)
    (mi : IntegrableOn M U ν)
    (bd : ∀ᵐ y ∂ν.restrict U, formEnergy P G y * Real.exp (-Ψ y) ≤ M y) :
    IntegrableOn (fun y => formEnergy P G y * Real.exp (-Ψ y)) U ν := by
  have gm := formEnergy_aestronglyMeasurable op smooth pos
    (fun j => (gi j).aestronglyMeasurable)
  have wm := Real.continuous_exp.comp_aestronglyMeasurable reg.neg
  refine Integrable.mono' mi (gm.mul wm) ?_
  filter_upwards [ae_restrict_mem op.measurableSet, bd] with y hy cap
  exact (Real.norm_of_nonneg (mul_nonneg (formEnergy_nonneg (pos y hy) G)
    (Real.exp_pos _).le)).trans_le cap

end Kahler
