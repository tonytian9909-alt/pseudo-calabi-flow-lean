module

public import Kahler.TestForm
public import Kahler.LocalMinimum
import Mathlib.Tactic.Ring

/-! # Classical semipositivity and upper tests

A diagonal complex Hessian entry is one quarter of the sum of two real
second directional derivatives. An affine holomorphic pullback turns
each Hermitian quadratic form value into such an entry. This only uses
C² regularity at the point of contact.
-/
@[expose] public section
namespace Kahler
open Filter Matrix ComplexHessian
open PotentialChart (complexify)
open scoped Topology ComplexOrder

namespace ComplexHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E}

/-- The derivative of the antiholomorphic component of a real differential. -/
theorem fderiv_dbar_real (h : ContDiffAt ℝ 2 u x) (U V W : E) :
    fderiv ℝ (dbar U V (complexify u)) x W =
      ((fderiv ℝ (fderiv ℝ u) x W U : ℂ) +
        Complex.I * (fderiv ℝ (fderiv ℝ u) x W V : ℂ)) / 2 := by
  let D : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ U) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ V))
  have e : dbar U V (complexify u) =ᶠ[𝓝 x] D ∘ fderiv ℝ u := by
    filter_upwards [h.eventually (by simp)] with y hy
    have d : fderiv ℝ (complexify u) y = Complex.ofRealCLM.comp (fderiv ℝ u y) :=
      (Complex.ofRealCLM.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [dbar_eq, dir, d]
    rfl
  have du := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [e.fderiv_eq, div_eq_inv_mul]
  exact DFunLike.congr_fun (D.hasFDerivAt.comp x du.hasFDerivAt).fderiv W

theorem dz_dbar_diagonal (h : ContDiffAt ℝ 2 u x) (U V : E) :
    dz U V (dbar U V (complexify u)) x =
      (((fderiv ℝ (fderiv ℝ u) x U U + fderiv ℝ (fderiv ℝ u) x V V) / 4 : ℝ) : ℂ) := by
  rw [dz, fderiv_dbar_real h, fderiv_dbar_real h, h.isSymmSndFDerivAt (by simp) U V]
  apply Complex.ext <;>
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem dz_dbar_nonneg (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) (U V : E) :
    0 ≤ dz U V (dbar U V (complexify u)) x := by
  rw [dz_dbar_diagonal h]
  exact Complex.nonneg_iff.mpr ⟨div_nonneg (add_nonneg (d2_nonneg h hm U) (d2_nonneg h hm V))
    (by norm_num), rfl⟩

end ComplexHessian

open ComplexCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the row convention for the complex Jacobian, a row equal to v*
produces v* H v on the diagonal of the pulled-back Hessian. -/
theorem ComplexCoordinates.gram_posSemidef_of_isLocalMin {u : (ι → ℂ) → ℝ} {x : ι → ℂ}
    (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) :
    (gram X Y (complexify u) x).PosSemidef := by
  have hu : ContDiffAt ℝ 2 (complexify u) x := contDiff_ofReal h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j : 1
    exact conj_metric X Y hu (fun _ => Complex.conj_ofReal _) j i
  intro v
  rcases isEmpty_or_nonempty ι with e | hi
  · simp [dotProduct]
  obtain ⟨i⟩ := hi
  let A : Matrix ι ι ℂ := Matrix.of fun _ j => star (v j)
  have ha : ContDiffAt ℝ 2 (affine x A) 0 := (affine_smooth x A).contDiffAt.restrict_scalars ℝ
  have d : ContDiffAt ℝ 2 (u ∘ affine x A) 0 :=
    ContDiffAt.comp _ (by rw [affine_zero]; exact h) ha
  have m : IsLocalMin (u ∘ affine x A) 0 :=
    IsLocalMin.comp_continuous (by rw [affine_zero]; exact hm) ha.continuousAt
  have p : 0 ≤ (A * gram X Y (complexify u) x * Aᴴ) i i := by
    rw [← gram_affine x A hu]
    exact dz_dbar_nonneg d m (X i) (Y i)
  rw [Matrix.mul_assoc] at p
  simpa only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    star_star, Pi.star_apply, Matrix.mulVec, dotProduct] using p

namespace ComplexCover

variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ} {f : M → ℝ}

theorem Twice.upperTest (hf : a.Twice f)
    (pos : ∀ i y, y ∈ (a.e i).source → (a.testForm θ f i y).PosSemidef) :
    a.UpperTest θ f := by
  intro i y hy g hg eq le
  have d := (hf i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have m : IsLocalMin (g - f ∘ a.e i) y := by
    filter_upwards [le] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply, eq, sub_self]
    exact sub_nonneg.mpr hz
  have p := gram_posSemidef_of_isLocalMin (u := g - f ∘ a.e i) (hg.sub d) m
  have e : complexify (g - f ∘ a.e i) = complexify g - complexify (f ∘ a.e i) :=
    funext fun _ => Complex.ofReal_sub _ _
  rw [e, gram_sub X Y (f := complexify g) (g := complexify (f ∘ a.e i))
    (contDiff_ofReal hg) (contDiff_ofReal d)] at p
  have q := (pos i y hy).add p
  rwa [testForm, add_assoc, add_comm _ (_ - _), sub_add_cancel] at q

theorem Twice.upperTest_iff (hf : a.Twice f) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) :
    a.UpperTest θ f ↔ ∀ i y, y ∈ (a.e i).source → (a.testForm θ f i y).PosSemidef := by
  refine ⟨fun h i y hy => ?_, hf.upperTest⟩
  exact h i y hy (f ∘ a.e i) ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hy))
    rfl (Eventually.of_forall fun _ => le_rfl)

end ComplexCover
end Kahler
