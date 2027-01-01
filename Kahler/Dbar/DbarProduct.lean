module

public import Kahler.SpeedDual
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-! # Holomorphic multiples of a real cutoff -/
@[expose] public section
namespace Kahler
open ComplexHessian ComplexCoordinates
open PotentialChart (complexify)

/-- Multiplication by a smooth complex coefficient preserves local
Lipschitz regularity even on a non-open subset of the chart. -/
theorem locallyLipschitzOn_mul_holomorphic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {h : E → ℂ} {F : E → ℝ}
    (hh : ∀ x ∈ U, ContDiffAt ℂ 2 h x) (hF : LocallyLipschitzOn U F) :
    LocallyLipschitzOn U (fun x => h x * (F x : ℂ)) := by
  have lip : LocallyLipschitzOn U h := by
    intro x hx
    obtain ⟨K, t, ht, hK⟩ := ((hh x hx).of_le (m := 1) (by norm_num)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  have mul : ContDiff ℝ 1 (fun p : ℂ × ℝ => p.1 * (p.2 : ℂ)) :=
    contDiff_fst.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact locallyLipschitzOn_iff_restrict.mpr
    (mul.locallyLipschitz.comp (lip.restrict.prodMk hF.restrict))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ComplexCoordinates.dbar_holomorphic {h : (ι → ℂ) → ℂ} {y : ι → ℂ}
    (dh : DifferentiableAt ℂ h y) (j : ι) : dbar (X j) (Y j) h y = 0 := by
  rw [dbar, Y_eq, dh.fderiv_restrictScalars ℝ]
  change (fderiv ℂ h y (X j) + Complex.I * fderiv ℂ h y (Complex.I • X j)) / 2 = 0
  simp [map_smul, ← mul_assoc]

/-- The ∂̄ product rule at a point of real differentiability of the second factor. -/
theorem ComplexCoordinates.dbar_mul_holomorphic {h f : (ι → ℂ) → ℂ} {y : ι → ℂ}
    (dh : DifferentiableAt ℂ h y) (df : DifferentiableAt ℝ f y) (j : ι) :
    dbar (X j) (Y j) (fun x => h x * f x) y = h y * dbar (X j) (Y j) f y := by
  rw [dbar_eq, ScalarHessian.dir_mul _ _ _ (dh.restrictScalars ℝ) df, ← dbar_eq,
    dbar_holomorphic dh, mul_zero, add_zero]

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} (k : a.Potential)

/-- Hermitian scaling of a (0,1)-covector, without nonvanishing assumptions. -/
theorem dbarNormSq_smul (i : κ) (y : ι → ℂ) (z : ℂ) (p : ι → ℂ) :
    k.dbarNormSq i y (z • p) = ‖z‖^2 * k.dbarNormSq i y p := by
  have e : MixedGradient.tensor (star (z • p)) =
      ((‖z‖^2 : ℝ) : ℂ) • MixedGradient.tensor (star p) := by
    ext j l : 1
    simp only [MixedGradient.tensor, Matrix.of_apply, Matrix.smul_apply,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
      starRingEnd_self_apply, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [dbarNormSq, MatrixCalculus.dbarSquare, e, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- The energy density of a holomorphic multiple of a real cutoff
is exactly the cutoff energy weighted by the squared modulus. -/
theorem dbarNormSq_mul_holomorphic (i : κ) {h : (ι → ℂ) → ℂ} {F : (ι → ℂ) → ℝ}
    {y : ι → ℂ} (dh : DifferentiableAt ℂ h y) (dF : DifferentiableAt ℝ F y) :
    k.dbarNormSq i y (fun j => dbar (X j) (Y j) (fun x => h x * (F x : ℂ)) y) =
      ‖h y‖^2 * k.localGradientSq F i y := by
  have dc : DifferentiableAt ℝ (complexify F) y :=
    Complex.ofRealCLM.differentiableAt.comp y dF
  rw [← k.dbarNormSq_eq_localGradientSq i dF, ← k.dbarNormSq_smul]
  exact congrArg (k.dbarNormSq i y) (funext (dbar_mul_holomorphic dh dc))

end ComplexCover.Potential
end Kahler
