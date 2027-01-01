module

public import Kahler.DDbarFundamental
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! # Real positivity and the projected complex Hessian

For an almost complex structure J one convention starts with the unscaled
one-form -du ∘ J, takes its exterior derivative, projects to type (1,1)
and divides by two. In a holomorphic chart this agrees with the fundamental
form of the complex Hessian. The coordinate identification can be any real
linear equivalence, so the real model need not carry the coordinate norm.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix MatrixCalculus ComplexHessian Filter
open PotentialChart (complexify)
open scoped ComplexOrder Topology

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
local notation "W" => (ι → ℂ)

theorem fundamental_J_right (h : A.IsHermitian) (v w : W) :
    fundamental A ![v, Complex.I • w] = realMetricForm A v w := by
  rw [fundamental_apply_dot h, star_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_I, neg_mul Complex.I, Complex.neg_im, Complex.I_mul_im,
    realMetricForm_apply]
  ring

theorem fundamental_J_invariant (h : A.IsHermitian) (v w : W) :
    fundamental A ![Complex.I • v, Complex.I • w] = fundamental A ![v, w] := by
  rw [fundamental_J_right h, fundamental_metric h]

/-- The row convention places the conjugation on the second vector.
Testing at `star v` recovers mathlib's column convention. -/
theorem posDef_iff_fundamental_pos (h : A.IsHermitian) :
    A.PosDef ↔ ∀ v : W, v ≠ 0 → 0 < fundamental A ![v, Complex.I • v] := by
  simp only [fundamental_J_right h]
  refine ⟨realMetricForm_pos, fun hp => PosDef.of_dotProduct_mulVec_pos h ?_⟩
  intro v hv
  have hh := hp (star v) (star_ne_zero.mpr hv)
  rw [realMetricForm_apply, star_star] at hh
  exact Complex.pos_iff.mpr ⟨pos_of_mul_pos_right hh zero_le_two,
    (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp h v).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : E → E →L[ℝ] E} {u : E → ℝ} {x : E} {f : (ι → ℂ) → ℝ}

/-- The exterior derivative of -du ∘ J. Differentiation includes the
variation of J in the chart. -/
def unscaledDDc (J : E → E →L[ℝ] E) (u : E → ℝ) (x v w : E) : ℝ :=
  let α := fun y => -((fderiv ℝ u y).comp (J y))
  fderiv ℝ α x v w - fderiv ℝ α x w v

/-- First project the real exterior derivative to type (1,1), then take
one half to obtain the normalization of i∂∂̄. -/
def projectedDDc (J : E → E →L[ℝ] E) (u : E → ℝ) (x v w : E) : ℝ :=
  (unscaledDDc J u x v w + unscaledDDc J u x (J x v) (J x w)) / 2 / 2

variable [DecidableEq ι] (e : E ≃L[ℝ] (ι → ℂ))
  (hJ : ∀ᶠ y in 𝓝 x, ∀ v, e (J y v) = Complex.I • e v)
  (hu : u =ᶠ[𝓝 x] f ∘ e) (hf : ContDiffAt ℝ 2 f (e x))

theorem gram_isHermitian {z : W} (h : ContDiffAt ℝ 2 f z) :
    (gram X Y (complexify f) z).IsHermitian := by
  ext i j : 1
  exact conj_metric X Y (contDiff_ofReal h) (fun _ => Complex.conj_ofReal _) j i

include hJ hu hf

/-- The factor two comes from the choice of primitive. Only the germs
of the potential and the complex structure enter the calculation. -/
theorem unscaled_ddc_eq_twice_fundamental (v w : E) :
    unscaledDDc J u x v w = 2 * fundamental (gram X Y (complexify f) (e x)) ![e v, e w] := by
  let L := (ContinuousLinearMap.compL ℝ E W ℝ).flip e.toContinuousLinearMap
  have eq : (fun y => -((fderiv ℝ u y).comp (J y))) =ᶠ[𝓝 x] (2 : ℝ) • (L ∘ dc f ∘ e) := by
    have reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (e y) :=
      e.continuous.continuousAt.eventually (hf.eventually (by simp))
    filter_upwards [hJ, hu.fderiv (𝕜 := ℝ), reg] with y hj hd hy
    ext a
    change -fderiv ℝ u y (J y a) = 2 * dc f (e y) (e a)
    rw [hd, ((hy.differentiableAt (by simp)).hasFDerivAt.comp y e.hasFDerivAt).fderiv]
    change -fderiv ℝ f (e y) (e (J y a)) = _
    rw [hj, dc_apply]
    ring
  have d : DifferentiableAt ℝ (dc f) (e x) :=
    dcLinear.differentiableAt.comp _ ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have dl := (L.hasFDerivAt.comp x (d.hasFDerivAt.comp x e.hasFDerivAt)).const_smul (2 : ℝ)
  dsimp only [unscaledDDc]
  rw [eq.fderiv_eq, dl.fderiv, fundamental_gram hf, mul_sub]
  rfl

theorem projected_ddc_eq_fundamental (v w : E) :
    projectedDDc J u x v w = fundamental (gram X Y (complexify f) (e x)) ![e v, e w] := by
  unfold projectedDDc
  rw [unscaled_ddc_eq_twice_fundamental e hJ hu hf,
    unscaled_ddc_eq_twice_fundamental e hJ hu hf, hJ.self_of_nhds, hJ.self_of_nhds,
    fundamental_J_invariant (gram_isHermitian hf)]
  ring

/-- Compare the full perturbed two-forms before taking exterior powers.
Neither form needs to be positive for this identity. -/
theorem fundamental_add_gram_eq_projected (A : Matrix ι ι ℂ) (v w : E) :
    fundamental (A + gram X Y (complexify f) (e x)) ![e v, e w] =
      fundamental A ![e v, e w] + projectedDDc J u x v w := by
  rw [projected_ddc_eq_fundamental e hJ hu hf, ← fundamentalCLM_apply, map_add]
  rfl

/-- The admissibility test for the perturbed real form is exactly positivity
of the perturbed complex coefficient matrix. -/
theorem posDef_add_gram_iff_projected_pos (h : A.IsHermitian) :
    (A + gram X Y (complexify f) (e x)).PosDef ↔
      ∀ v : E, v ≠ 0 →
        0 < fundamental A ![e v, e (J x v)] + projectedDDc J u x v (J x v) := by
  rw [posDef_iff_fundamental_pos (h.add (gram_isHermitian hf)), e.surjective.forall]
  simp only [← hJ.self_of_nhds, fundamental_add_gram_eq_projected e hJ hu hf,
    ne_eq, map_eq_zero_iff e e.injective]

end Kahler.ComplexCoordinates
