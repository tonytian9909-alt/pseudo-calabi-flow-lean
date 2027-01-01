module

public import Kahler.InteriorLpReference
public import Kahler.RealPrincipal
import Kahler.HolderSpaces.JetFamilyComp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Coordinate changes for interior Lᵖ estimates

Transform the principal symbol contravariantly. In the reverse
direction, transporting first and second derivatives costs the larger
of the norms of the two pullbacks. The measure is transported exactly.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open MeasureTheory Set ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)

theorem second_linear_at {u : F → ℝ} {x : E} (reg : ContDiffAt ℝ 2 u (e x)) :
    fderiv ℝ (fderiv ℝ (u ∘ e)) x =
      pullHess e.toContinuousLinearMap (fderiv ℝ (fderiv ℝ u) (e x)) := by
  rw [Little.second_comp reg e.contDiff.contDiffAt]
  rw [show fderiv ℝ (⇑e) = fun _ => e.toContinuousLinearMap from funext fun _ => e.fderiv,
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

def jetCost : ℝ := max ‖e.symm.toContinuousLinearMap‖ ‖pullHess e.symm.toContinuousLinearMap‖

theorem norm_derivativePair {u : F → ℝ} {x : E} (reg : ContDiffAt ℝ 2 u (e x)) :
    ‖derivativePair u (e x)‖ ≤ jetCost e * ‖derivativePair (u ∘ e) x‖ := by
  let T := derivativePair (u ∘ e) x
  have df : fderiv ℝ u (e x) = T.1.comp e.symm.toContinuousLinearMap := by
    change _ = (fderiv ℝ (u ∘ e) x).comp _
    rw [fderiv_comp _ (reg.differentiableAt (by norm_num)) e.hasFDerivAt.differentiableAt, e.fderiv]
    ext; simp
  have dd : fderiv ℝ (fderiv ℝ u) (e x) = pullHess e.symm.toContinuousLinearMap T.2 := by
    change _ = pullHess _ (fderiv ℝ (fderiv ℝ (u ∘ e)) x)
    rw [second_linear_at e reg, pullHess_inverse]
  rw [derivativePair, Prod.norm_def]
  apply max_le
  · rw [df]
    refine (opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul (le_max_left _ _) (norm_fst_le T) (norm_nonneg _) (by unfold jetCost; positivity)
  · rw [dd]
    refine ((pullHess e.symm.toContinuousLinearMap).le_opNorm T.2).trans ?_
    exact mul_le_mul (le_max_right _ _) (norm_snd_le T) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg _))

theorem transform_lower {A : F → Hess F →L[ℝ] ℝ} {D : Set F} {c : ℝ} (hc : 0 < c)
    (ell : ∀ x ∈ D, ∀ ξ : F →L[ℝ] ℝ, c * ‖ξ‖^2 ≤ A x (ξ.smulRight ξ)) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ e ⁻¹' D, ∀ ξ : E →L[ℝ] ℝ,
      l * ‖ξ‖^2 ≤ transform e A x (ξ.smulRight ξ) := by
  let k := max ‖e.toContinuousLinearMap‖ 1
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨c / k^2, by positivity, fun x hx ξ => ?_⟩
  let η := ξ.comp e.symm.toContinuousLinearMap
  have id : η.comp e.toContinuousLinearMap = ξ := by ext; simp [η]
  have bound : ‖ξ‖ ≤ ‖η‖ * k :=
    (congrArg norm id.symm).le.trans ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
  calc
    _ ≤ c / k^2 * (‖η‖ * k)^2 := by gcongr
    _ = c * ‖η‖^2 := by field_simp
    _ ≤ _ := ell _ hx η

variable {d : ℕ}
local notation "R" => EuclideanSpace ℝ (Fin d)

theorem interiorMatrix_of_symbol {V : Set R} (hd : IsCompact (closure V))
    {A : R → Hess R →L[ℝ] ℝ} (ca : ContinuousOn A (closure V))
    {c : ℝ} (hc : 0 < c)
    (ell : ∀ x ∈ closure V, ∀ ξ : R →L[ℝ] ℝ, c * ‖ξ‖^2 ≤ A x (ξ.smulRight ξ)) :
    InteriorMatrix V (fun x => matrixCoeff (A x)) := by
  obtain ⟨M,bound⟩ := hd.exists_bound_of_continuousOn ca
  exact ⟨fun x _ => matrixCoeff_symm (A x),
    fun _ _ => ((ca.clm_apply continuousOn_const).add
      (ca.clm_apply continuousOn_const)).div_const _,
    ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),fun x hx i j =>
      (abs_matrixCoeff_le (A x) i j).trans ((bound x hx).trans (le_max_left _ _))⟩,
    ⟨c,hc,fun x hx => matrixCoeff_elliptic (ell x hx)⟩⟩

end Kahler.Schauder
