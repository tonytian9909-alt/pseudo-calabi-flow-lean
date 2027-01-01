module

public import Kahler.Dbar.FlatDbar
import Kahler.GradientChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The complex Hessian of a regularized logarithmic pole

Differentiate the exponential of the logarithm to express the Levi form
as a rank-one correction. In the convention ∂ᵢ ∂̄ⱼ the conjugate occurs in
the first index. The determinant is the ordinary complex determinant,
before multiplication by the exterior-power factor.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates ComplexHessian Matrix Filter
open PotentialChart (complexify)
open scoped ComplexOrder ComplexConjugate ContDiff Topology

/-- Pointwise logarithmic chain rule with no coordinate or dimension
conditions on the real ambient space. -/
theorem ComplexHessian.gram_log {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : ι → E) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) :
    let b := fun i => dbar (U i) (V i) (complexify f) x
    gram U V (complexify fun y => Real.log (f y)) x =
      (f x)⁻¹ • (gram U V (complexify f) x - (f x)⁻¹ • vecMulVec (star b) b) := by
  let u := complexify (fun y => Real.log (f y))
  have du : ContDiffAt ℝ 2 u x := contDiff_ofReal (hf.log hp.ne')
  have ex : (fun y => Complex.exp (u y)) =ᶠ[𝓝 x] complexify f := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact (Complex.ofReal_exp _).symm.trans (congrArg Complex.ofReal (Real.exp_log hy))
  have dzlog (i) : dz (U i) (V i) u x =
      (f x)⁻¹ • conj (dbar (U i) (V i) (complexify f) x) := by
    rw [ScalarHessian.dbar_real _ _ ((contDiff_ofReal hf).differentiableAt (by norm_num))
      (Eventually.of_forall fun _ => Complex.conj_ofReal _), starRingEnd_self_apply]
    exact ScalarHessian.dz_comp_real _ _ (hf.differentiableAt (by norm_num))
      (Real.hasDerivAt_log hp.ne')
  have db (j) : dbar (U j) (V j) u x = (f x)⁻¹ • dbar (U j) (V j) (complexify f) x := by
    rw [ScalarHessian.dbar_real _ _ (du.differentiableAt (by norm_num))
      (Eventually.of_forall fun _ => Complex.conj_ofReal _),dzlog,Complex.real_smul,
      map_mul,Complex.conj_ofReal,starRingEnd_self_apply,Complex.real_smul]
  have link (i j) : gram U V (complexify f) x i j = (f x : ℂ) *
      (gram U V u x i j + dz (U i) (V i) u x * dbar (U j) (V j) u x) := by
    rw [← gram_congr U V ex]
    simpa only [gram,of_apply,ex.self_of_nhds] using ScalarHessian.metric_exp U V du i j
  ext i j : 1
  change gram U V u x i j = _
  rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
    Pi.star_apply,Complex.star_def,link,dzlog,db]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  have nz := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

namespace MixedGradient

variable {ι : Type*} [Fintype ι] {ε : ℝ}
local notation "W" => (ι → ℂ)

def logMass (q : W) (ε : ℝ) (z : W) := Real.log (mass (z - q) + ε)

theorem logMass_smooth (q : W) (he : 0 < ε) : ContDiff ℝ ∞ (logMass q ε) :=
  ((mass_smooth.comp (contDiff_id.sub contDiff_const)).add contDiff_const).log
    fun _ => (add_pos_of_nonneg_of_pos (mass_nonneg _) he).ne'

theorem dot_star_eq_mass (w : W) : w ⬝ᵥ star w = (mass w : ℂ) :=
  trace_tensor w

variable [DecidableEq ι]

theorem dbar_centered_mass (q : W) (j : ι) :
    dbar (X j) (Y j) (complexify fun y => mass (y-q)) = fun z => (z-q) j := by
  funext z
  change dbar _ _ (fun y => complexify mass (y-q)) z = _
  rw [dbar,fderiv_comp_sub]
  exact congrFun (dbar_mass j) (z-q)

theorem gram_logMass (q z : W) (he : 0 < ε) :
    let D := mass (z-q) + ε
    gram X Y (complexify (logMass q ε)) z =
      D⁻¹ • (1 - D⁻¹ • vecMulVec (star (z-q)) (z-q)) := by
  let f (y : W) := mass (y-q) + ε
  have df : ContDiffAt ℝ 2 f z :=
    ((mass_smooth.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt.add
      contDiffAt_const
  have eq : complexify f = fun y => complexify (fun x => mass (x-q)) y + (ε:ℂ) :=
    funext fun _ => Complex.ofReal_add _ _
  have g : gram X Y (complexify f) z = 1 := by
    rw [eq,gram_add_const]
    simpa only [one_mul,one_smul] using gram_centered_mass 1 q z
  have db : (fun i => dbar (X i) (Y i) (complexify f) z) = z-q := by
    funext i
    rw [eq,dbar,fderiv_add_const]
    exact congrFun (dbar_centered_mass q i) z
  simpa only [g,db] using! gram_log X Y df (add_pos_of_nonneg_of_pos (mass_nonneg _) he)

/-- Cauchy–Schwarz as a matrix inequality in the coordinate convention. -/
theorem mass_sub_rank_one (w : W) :
    (mass w • (1 : Matrix ι ι ℂ) - vecMulVec (star w) w).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(PosSemidef.one.smul (mass_nonneg w)).isHermitian.sub
      (posSemidef_vecMulVec_star_self w).isHermitian,fun x => ?_⟩
  have cs := (PosDef.one (n := ι) (R := ℂ)).star_dotProduct_mulVec_mul_le (star w) x
  rw [star_star,one_mulVec,one_mulVec,dot_star_eq_mass] at cs
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    vecMulVec_mulVec,dotProduct_smul,star_dotProduct_star,sub_nonneg,Complex.real_smul]
  exact cs

/-- The determinant lemma for a rank-one correction to the identity. -/
theorem det_one_sub_rank_one (w : W) (s : ℝ) :
    (1 - s • vecMulVec (star w) w).det = ((1 - s * mass w : ℝ) : ℂ) := by
  rw [sub_eq_add_neg,← neg_smul,← smul_vecMulVec,vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,dot_star_eq_mass,
    Complex.real_smul,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
  push_cast
  rfl

/-- Strict positivity persists at the center and on every complex line. -/
theorem gram_logMass_pos (q z : W) (he : 0 < ε) :
    (gram X Y (complexify (logMass q ε)) z).PosDef := by
  let w := z-q
  let D := mass w + ε
  have hd : 0 < D := add_pos_of_nonneg_of_pos (mass_nonneg _) he
  have pos := ((PosDef.one (n := ι) (R := ℂ)).smul he).add_posSemidef (mass_sub_rank_one w)
  rw [← add_sub_assoc,← add_smul,add_comm ε] at pos
  have inner := pos.smul (inv_pos.mpr hd)
  rw [smul_sub,inv_smul_smul₀ hd.ne'] at inner
  rw [gram_logMass q z he]
  exact inner.smul (inv_pos.mpr hd)

/-- Exact complex determinant, including the empty frame. -/
theorem det_gram_logMass (q z : W) (he : 0 < ε) :
    (gram X Y (complexify (logMass q ε)) z).det =
      ((ε / (mass (z-q) + ε)^(Fintype.card ι + 1) : ℝ) : ℂ) := by
  rw [gram_logMass q z he,det_smul_of_tower,det_one_sub_rank_one,Complex.real_smul,
    ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hd := add_pos_of_nonneg_of_pos (mass_nonneg (z-q)) he
  rw [pow_succ,inv_pow]
  field_simp
  ring

theorem det_gram_logMass_re (q z : W) (he : 0 < ε) :
    (gram X Y (complexify (logMass q ε)) z).det.re =
      ε / (mass (z-q) + ε)^(Fintype.card ι + 1) := by
  rw [det_gram_logMass q z he,Complex.ofReal_re]

end MixedGradient
end Kahler
