module

public import Kahler.ComplexHessianMap
public import Kahler.LinearizedTrace
public import Kahler.EuclideanSchauder
import Kahler.CoordinateJacobian
import Kahler.MatrixInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Ring

/-! # The real principal symbol of a complex Laplacian

The two Wirtinger factors each contribute a half. Positivity on real
covectors follows from positivity of the inverse Hermitian matrix.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexHessian
open ComplexCoordinates Matrix Set Filter
open scoped ComplexOrder Matrix.Norms.Operator Topology

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "W" => (I → ℂ)
local notation "Mat" => (Matrix I I ℂ)
local notation "Hess" => (Schauder.Hess W)
local notation "Dual" => (W →L[ℝ] ℝ)

local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

/-- Contract a real second derivative with the inverse complex metric. -/
def principalSymbol (g : Mat) : Hess →L[ℝ] ℝ :=
  let tr := Complex.reCLM.comp (traceLinearMap I ℝ ℂ).toContinuousLinearMap
  tr.comp (((ContinuousLinearMap.mul ℝ Mat) g⁻¹).comp fromRealSecond)

theorem principalSymbol_apply (g : Mat) (D : Hess) :
    principalSymbol g D = MatrixCalculus.relativeReal g (fromRealSecond D) := rfl

private def covector (ξ : Dual) (i : I) : ℂ :=
  ((ξ (X i) : ℂ) - Complex.I * ξ (Y i)) / 2

private theorem covector_ne_zero {ξ : Dual} (h : ξ ≠ 0) : covector ξ ≠ 0 := by
  intro hz
  apply h
  ext v
  rw [expand v, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrFun hz i
  have a : ξ (X i) = 0 := by simpa [covector] using congrArg Complex.re hi
  have b : ξ (Y i) = 0 := by simpa [covector] using congrArg Complex.im hi
  have split : v i • X i = (v i).re • X i + (v i).im • Y i := by
    rw [Y_eq, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [split, map_add, map_smul, map_smul, a, b, smul_zero, smul_zero, zero_add]

private theorem fromRealSecond_rank_one (ξ : Dual) :
    fromRealSecond (ξ.smulRight ξ) = vecMulVec (covector ξ) (star (covector ξ)) := by
  ext i j : 1
  rw [fromRealSecond_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Complex.ofReal_mul, vecMulVec_apply, Pi.star_apply, Complex.star_def, covector, map_div₀,
    map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem principalSymbol_pos {g : Mat} (hg : g.PosDef) {ξ : Dual} (h : ξ ≠ 0) :
    0 < principalSymbol g (ξ.smulRight ξ) := by
  rw [principalSymbol_apply, MatrixCalculus.relativeReal, fromRealSecond_rank_one,
    mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact (Complex.pos_iff.mp (hg.inv.dotProduct_mulVec_pos (covector_ne_zero h))).1

theorem principalSymbol_contDiffAt {g : Mat} (hg : g.PosDef) :
    ContDiffAt ℝ 1 principalSymbol g := by
  have inv : ContDiffAt ℝ 1 (fun M : Mat => M⁻¹) g :=
    MatrixCalculus.contDiff_inv (g := id) contDiffAt_id (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  exact contDiffAt_const.clm_comp
    (((ContinuousLinearMap.mul ℝ Mat).contDiff.contDiffAt.comp g inv).clm_comp contDiffAt_const)

/-- Compactness in both variables yields a lower bound uniform in the
metric and the real covector. The unit sphere may be empty. -/
theorem principalSymbol_lower {S : Set Mat} (hs : IsCompact S) (pos : ∀ g ∈ S, g.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ g ∈ S, ∀ ξ : Dual, c * ‖ξ‖^2 ≤ principalSymbol g (ξ.smulRight ξ) := by
  let L : Dual →L[ℝ] Dual →L[ℝ] Hess := StrongDual.smulRightL ℝ W Dual
  let D := S ×ˢ Metric.sphere (0 : Dual) 1
  have reg : ContinuousOn principalSymbol S :=
    fun g hg => (principalSymbol_contDiffAt (pos g hg)).continuousAt.continuousWithinAt
  have cont : ContinuousOn (fun p : Mat × Dual => principalSymbol p.1 (L p.2 p.2)) D :=
    (reg.comp continuousOn_fst (show MapsTo Prod.fst D S from fun _ h => h.1)).clm_apply
      ((L.continuous.comp continuous_snd).clm_apply continuous_snd).continuousOn
  have positive : ∀ p ∈ D, 0 < principalSymbol p.1 (L p.2 p.2) := fun p h =>
    principalSymbol_pos (pos _ h.1) (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero))
  obtain ⟨c,hc,lower⟩ := (hs.prod (isCompact_sphere _ _)).exists_forall_le' cont positive
  refine ⟨c,hc,fun g hg ξ => ?_⟩
  by_cases h : ξ = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have bound : c ≤ principalSymbol g (L (‖ξ‖⁻¹ • ξ) (‖ξ‖⁻¹ • ξ)) :=
    lower (g, ‖ξ‖⁻¹ • ξ)
      ⟨hg, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) h)⟩
  rw [map_smul L, smul_apply, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    le_inv_mul_iff₀ hn, le_inv_mul_iff₀ hn] at bound
  rw [mul_comm c, sq, mul_assoc]
  exact bound

/-- A Hölder metric equal to the identity off a compact set supplies
all coefficient hypotheses in the real whole-space estimate. -/
theorem uniform_principal {A : W → Mat} (pos : ∀ x, (A x).PosDef)
    (supp : HasCompactSupport (A - fun _ => 1)) {β : ℝ} (hp : 0 < β)
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖A x - A y‖ ≤ C * dist x y ^ β) :
    Schauder.Uniform β (fun x => principalSymbol (A x)) := by
  obtain ⟨C,hC,holder⟩ := b
  have ca : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have small : Tendsto (fun y => C * dist y x ^ β) (𝓝 x) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne', Pi.mul_def] using
        (continuous_const (y := C) |>.mul ((continuous_id.dist (continuous_const (y := x))).rpow_const
          (p := β) (fun _ => .inr hp.le))).tendsto x
    exact squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [dist_eq_norm]; exact holder y x) small
  have hs : IsCompact (range A) := by
    have h := (supp.isCompact_range (ca.sub continuous_const)).image
      (continuous_id.add (continuous_const (y := (1 : Mat))))
    simpa [← range_comp, Function.comp_def] using h
  have ps : ∀ g ∈ range A, g.PosDef := by
    rintro _ ⟨x,rfl⟩
    exact pos x
  obtain ⟨c,hc,lower⟩ := principalSymbol_lower hs ps
  refine ⟨⟨c,hc,fun x => lower (A x) (mem_range_self x)⟩,?_⟩
  have lip : LocallyLipschitzOn (range A) principalSymbol := by
    intro g hg
    obtain ⟨K,s,hn,h⟩ := (principalSymbol_contDiffAt (ps g hg)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hn,h⟩
  obtain ⟨K,hK⟩ := lip.exists_lipschitzOnWith_of_compact hs
  obtain ⟨R,hR⟩ := hs.bddAbove_image hK.continuousOn.norm
  refine ⟨max R (K * C), le_max_of_le_right (mul_nonneg K.coe_nonneg hC), fun x =>
    (hR (mem_image_of_mem _ (mem_range_self x))).trans (le_max_left _ _), fun x y => ?_⟩
  have bd := hK.dist_le_mul (A x) (mem_range_self x) (A y) (mem_range_self y)
  rw [dist_eq_norm, dist_eq_norm] at bd
  apply bd.trans
  apply (mul_le_mul_of_nonneg_left (holder x y) K.coe_nonneg).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

end Kahler.ComplexHessian
