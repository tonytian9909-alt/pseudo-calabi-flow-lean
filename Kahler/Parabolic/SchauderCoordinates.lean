module

public import Kahler.EuclideanSchauder
import Kahler.HolderSpaces.JetFamilyComp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A linear change of space coordinates for Schauder estimates

The equation and the forcing are pulled back without rescaling time.
The coefficient acts on the reverse pullback of the Hessian. The
Hölder factors depend only on the fixed change of coordinates.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Function ContinuousLinearMap

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : W → Hess W →L[ℝ] ℝ} {β : ℝ}

/-- Precompose both arguments of a bilinear form. -/
def pullHess (L : E →L[ℝ] W) : Hess W →L[ℝ] Hess E :=
  let T : Hess W →ₗ[ℝ] Hess E := {
    toFun := fun H => H.bilinearComp L L
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }
  T.mkContinuous (‖L‖^2) fun H => by
    change ‖((H.comp L).flip.comp L).flip‖ ≤ _
    rw [opNorm_flip]
    refine (opNorm_comp_le _ _).trans ?_
    rw [opNorm_flip, sq, mul_comm (‖L‖ * _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (opNorm_comp_le H L) (norm_nonneg _)

theorem pullHess_apply (L : E →L[ℝ] W) (H : Hess W) (x y : E) :
    pullHess L H x y = H (L x) (L y) := rfl

theorem second_linear {g : W → ℝ} (reg : ContDiff ℝ 2 g) (L : E →L[ℝ] W) (x : E) :
    fderiv ℝ (fderiv ℝ (g ∘ L)) x =
      pullHess L (fderiv ℝ (fderiv ℝ g) (L x)) := by
  rw [Little.second_comp (reg.contDiffAt) L.contDiff.contDiffAt]
  rw [show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv,
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

variable (e : E ≃L[ℝ] W)

theorem pullHess_inverse (H : Hess W) :
    pullHess e.symm.toContinuousLinearMap (pullHess e.toContinuousLinearMap H) = H := by
  ext x y
  simp [pullHess_apply]

def transform (A : W → Hess W →L[ℝ] ℝ) (x : E) : Hess E →L[ℝ] ℝ :=
  (A (e x)).comp (pullHess e.symm.toContinuousLinearMap)

/-- The base point changes along e and the covector along its inverse. -/
theorem transform_symbol (A : W → Hess W →L[ℝ] ℝ) (x : E) (ξ : E →L[ℝ] ℝ) :
    transform e A x (ξ.smulRight ξ) =
      let η := ξ.comp e.symm.toContinuousLinearMap
      A (e x) (η.smulRight η) := rfl

theorem holder_dist (h : 0 < β) (x y : E) :
    dist (e x) (e y) ^ β ≤ ‖e.toContinuousLinearMap‖ ^ β * dist x y ^ β := by
  rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
  apply Real.rpow_le_rpow dist_nonneg _ h.le
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact e.toContinuousLinearMap.le_opNorm _

theorem Uniform.transform (ha : Uniform β A) (h : 0 < β) :
    Uniform β (Schauder.transform e A) := by
  obtain ⟨⟨c,hc,ell⟩,M,hm,cap,diff⟩ := ha
  let k := max ‖e.toContinuousLinearMap‖ 1
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
  let P := pullHess e.symm.toContinuousLinearMap
  let S := max (‖e.toContinuousLinearMap‖ ^ β) 1
  have hs : 1 ≤ S := le_max_right _ _
  refine ⟨⟨c / k^2, by positivity, fun x ξ => ?_⟩, M * S * ‖P‖,
    mul_nonneg (mul_nonneg hm (zero_le_one.trans hs)) (norm_nonneg _),?_,?_⟩
  · rw [transform_symbol]
    let η := ξ.comp e.symm.toContinuousLinearMap
    have bound : ‖ξ‖ ≤ ‖η‖ * k := by
      have eq : η.comp e.toContinuousLinearMap = ξ := by ext; simp [η]
      exact (congrArg norm eq.symm).le.trans ((opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
    apply le_trans _ (ell _ η)
    calc
      _ ≤ c / k^2 * (‖η‖ * k)^2 := by gcongr
      _ = c * ‖η‖^2 := by field_simp
  · exact fun x => (opNorm_comp_le _ P).trans (mul_le_mul_of_nonneg_right
      ((cap (e x)).trans (le_mul_of_one_le_right hm hs)) (norm_nonneg _))
  · intro x y
    have b : dist (e x) (e y) ^ β ≤ S * dist x y ^ β :=
      (holder_dist e h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg dist_nonneg _))
    change ‖(A (e x) - A (e y)).comp P‖ ≤ _
    apply (opNorm_comp_le _ _).trans
    rw [mul_right_comm (M * S), mul_assoc M S]
    exact mul_le_mul_of_nonneg_right ((diff _ _).trans (mul_le_mul_of_nonneg_left b hm))
      (norm_nonneg _)

/-- Common compact support, time derivatives at both ends and the
right hand side of the equation all pass through the same map. -/
theorem Cauchy.transform {v f : ℝ → W → ℝ} (p : Cauchy A v f) :
    Cauchy (Schauder.transform e A) (fun t => v t ∘ e.toContinuousLinearMap)
      (fun t => f t ∘ e.toContinuousLinearMap) := by
  let G (z : ℝ × E) := (z.1, e z.2)
  have cg : Continuous G := continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have map : MapsTo G (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) := fun _ h => ⟨h.1,mem_univ _⟩
  refine ⟨?_,p.cont.comp cg.continuousOn map, p.source.comp cg.continuousOn map,
    ?_,fun t ht => (p.spatial t ht).comp e.toContinuousLinearMap.contDiff,?_,?_⟩
  · obtain ⟨K,hK,out⟩ := p.compact
    refine ⟨e.symm '' K,hK.image e.symm.continuous,fun t ht x hx => out t ht (e x) ?_⟩
    exact fun h => hx ⟨_,h,e.symm_apply_apply _⟩
  · rw [p.initial]; rfl
  · exact ((pullHess e.toContinuousLinearMap).continuous.comp_continuousOn
      (p.hessian.comp cg.continuousOn map)).congr fun z hz =>
        second_linear (p.spatial _ hz.1) _ _
  · intro t ht x
    rw [second_linear (p.spatial t ht), Schauder.transform, ContinuousLinearMap.comp_apply, pullHess_inverse]
    exact p.equation t ht (e x)

include e in
/-- Transfer a spatial Schauder bound along a fixed real isomorphism.
The estimate is chosen before the forcing and its size. -/
theorem WholeSpace.of_equiv (sch : WholeSpace E β) (hp : 0 < β) : WholeSpace W β := by
  intro A ha
  obtain ⟨C,hc,est⟩ := sch _ (ha.transform e hp)
  let S := max (‖e.toContinuousLinearMap‖ ^ β) 1
  have hs : 1 ≤ S := le_max_right _ _
  have sn := zero_le_one.trans hs
  let P := pullHess e.symm.toContinuousLinearMap
  refine ⟨‖P‖ * ‖e.symm.toContinuousLinearMap‖ ^ β * C * S, by positivity,
    fun v f p B hb size holder t ht x y => ?_⟩
  have rhs (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) (a b : E) :
      ‖f s (e a) - f s (e b)‖ ≤ dist a b ^ β * (S * B) := by
    apply (holder s hs' _ _).trans
    rw [← mul_assoc, mul_comm _ S]
    exact mul_le_mul_of_nonneg_right ((holder_dist e hp a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))) hb
  have diff := est _ _ (p.transform e) (S*B) (mul_nonneg sn hb)
    (fun s hs' a => (size s hs' (e a)).trans (le_mul_of_one_le_left hb hs)) rhs
    t ht (e.symm x) (e.symm y)
  have back := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left diff (norm_nonneg P))
  rw [map_sub, second_linear (p.spatial t ht), second_linear (p.spatial t ht)] at back
  simp only [P, pullHess_inverse, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at back
  refine back.trans ?_
  calc
    _ ≤ ‖P‖ * ((‖e.symm.toContinuousLinearMap‖ ^ β * dist x y ^ β) * (C * (S * B))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (holder_dist e.symm hp x y)
        (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end Kahler.Schauder
