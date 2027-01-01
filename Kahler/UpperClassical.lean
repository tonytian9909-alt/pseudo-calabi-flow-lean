module

public import Kahler.TestForm
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import Kahler.LocalMinimum
import Mathlib.Tactic.Ring

/-! # Classical semipositivity and upper tests

A diagonal complex Hessian entry is one quarter of the sum of two real
second directional derivatives. The Levi form converts
the chart matrix to a sesquilinear form on all complex directions.
This only uses C² regularity at the point of contact.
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

/-- The chart Jacobian uses rows. The Levi form is conjugate-linear in
its first argument, so the two basis vectors occur in reverse order. -/
theorem ComplexCoordinates.gram_entry_eq_leviForm {u : (ι → ℂ) → ℝ} {x : ι → ℂ}
    (h : ContDiffAt ℝ 2 u x) (i j : ι) :
    gram X Y (complexify u) x i j = TauCeti.leviForm u x (X j) (X i) := by
  change dz (X i) (Y i) (dbar (X j) (Y j) (complexify u)) x = _
  rw [dz, fderiv_dbar_real h, fderiv_dbar_real h, Y_eq, Y_eq]
  have symm := h.isSymmSndFDerivAt (by simp)
  apply Complex.ext
  · rw [TauCeti.re_leviForm_apply, symm (X j) (X i),
      symm (Complex.I • X j) (Complex.I • X i)]
    simp
    ring
  · rw [TauCeti.im_leviForm_apply, symm (Complex.I • X j) (X i),
      symm (X j) (Complex.I • X i)]
    simp
    ring

/-- Sesquilinear comparison, including the empty chart. -/
theorem ComplexCoordinates.gram_pairing_eq_leviForm {u : (ι → ℂ) → ℝ} {x : ι → ℂ}
    (h : ContDiffAt ℝ 2 u x) (v w : ι → ℂ) :
    v ⬝ᵥ gram X Y (complexify u) x *ᵥ star w = TauCeti.leviForm u x w v := by
  have basis (a : ι → ℂ) : (∑ i, a i • X i) = a := by
    ext j : 1
    simp [X, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← basis v, ← basis w]
  simp only [Matrix.mulVec, dotProduct, gram_entry_eq_leviForm h, map_sum,
    LinearMap.sum_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Pi.star_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- At a local minimum the real Hessian is nonnegative on both
the conjugated test direction and its rotation by I. -/
theorem ComplexCoordinates.gram_posSemidef_of_isLocalMin {u : (ι → ℂ) → ℝ} {x : ι → ℂ}
    (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) :
    (gram X Y (complexify u) x).PosSemidef := by
  have hu : ContDiffAt ℝ 2 (complexify u) x := contDiff_ofReal h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j : 1
    exact conj_metric X Y hu (fun _ => Complex.conj_ofReal _) j i
  intro v
  have eq := gram_pairing_eq_leviForm h (star v) (star v)
  rw [star_star, TauCeti.leviForm_apply_self h, TauCeti.hessianQuadraticForm_apply,
    TauCeti.hessianQuadraticForm_apply] at eq
  rw [eq, ← dz_dbar_diagonal h]
  exact dz_dbar_nonneg h hm _ _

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
