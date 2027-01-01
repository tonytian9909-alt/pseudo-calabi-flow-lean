module

public import Kahler.SmoothLift
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity

/-! # Smooth local translations with compact support

The parameter and spatial variables have separate cutoffs. The spatial
cutoff fixes the exterior of the chart. The parameter cutoff keeps the
spatial Lipschitz constant below one for the entire family.
-/
@[expose] public section
namespace Kahler
open Function Metric Set Filter
open scoped Topology ContDiff NNReal

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
theorem bijective_add_contraction {d : E → E} {K : ℝ≥0}
    (hk : K < 1) (hd : LipschitzWith K d) : Bijective (fun x => x + d x) := by
  have c (y : E) : ContractingWith K (fun x => y - d x) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_sub_left]
    exact hd.dist_le_mul x z
  constructor
  · intro x z eq
    apply (c (x + d x)).fixedPoint_unique'
    · exact add_sub_cancel_right _ _
    · exact sub_eq_iff_eq_add.mpr eq
  · intro y
    exact ⟨_,(sub_eq_iff_eq_add.mp (c y).fixedPoint_isFixedPt).symm⟩

variable [CompleteSpace A]

/-- The inverse depends smoothly on both the parameter and the target.
Only the perturbation in the spatial variable needs to be contractive. -/
theorem smooth_add_contraction {d : A → E → E}
    (hd : ContDiff ℝ ∞ (uncurry d)) (small : ∀ a, ∃ K < 1, LipschitzWith K (d a)) :
    ∃ g : A → E ≃ₜ E, (∀ a x, g a x = x + d a x) ∧
      ContDiff ℝ ∞ (fun z : A × E => (g z.1).symm z.2) := by
  let f := fun z : A × E => z.2 + d z.1 z.2
  have df : ContDiff ℝ ∞ f := contDiff_snd.add hd
  have b (a : A) : Bijective (fun x => f (a,x)) := by
    obtain ⟨_,hk,h⟩ := small a
    exact bijective_add_contraction hk h
  let e := fun a => Equiv.ofBijective _ (b a)
  let p := fun z : A × E => (z.1, f z)
  let inv := fun z : A × E => (z.1, (e z.1).symm z.2)
  have inj : Injective p := by
    rintro ⟨a,x⟩ ⟨c,y⟩ eq
    obtain rfl : a = c := congrArg Prod.fst eq
    exact Prod.ext rfl ((b a).1 (congrArg Prod.snd eq))
  have dp (z : A × E) : Bijective (fderiv ℝ p z) := by
    have D := (df.differentiable (by simp) z).hasFDerivAt
    rw [show fderiv ℝ p z = _ from (hasFDerivAt_fst.prodMk D).fderiv]
    apply SmoothBranch.triangular
    obtain ⟨K,hk,h⟩ := small z.1
    have hd' : DifferentiableAt ℝ (d z.1) z.2 :=
      ((hd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) z.2
    have l : LipschitzWith K (fderiv ℝ (d z.1) z.2) :=
      (fderiv ℝ (d z.1) z.2).lipschitzWith.weaken (norm_fderiv_le_of_lipschitz ℝ h)
    have eq := (D.comp (g := f) z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).unique
      ((hasFDerivAt_id z.2).add hd'.hasFDerivAt)
    rw [show (fun v : E => fderiv ℝ f z (0,v)) =
      fun v => v + fderiv ℝ (d z.1) z.2 v from funext fun v => DFunLike.congr_fun eq v]
    exact bijective_add_contraction hk l
  have di : ContDiff ℝ ∞ inv := by
    rw [← contDiffOn_univ]
    exact contDiffOn_lift (f := id) isOpen_univ inj.injOn (contDiff_fst.prodMk df).contDiffOn
      (fun z _ => dp z) (mapsTo_univ _ _) (fun z _ => Prod.ext rfl ((e z.1).apply_symm_apply z.2))
      contDiffOn_id le_rfl
  refine ⟨fun a => ⟨e a, ?_, ?_⟩, fun _ _ => rfl, di.snd⟩
  · exact df.continuous.comp (continuous_const.prodMk continuous_id)
  · exact di.snd.continuous.comp (continuous_const.prodMk continuous_id)

section Finite
variable [FiniteDimensional ℝ E] [HasContDiffBump E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem small_vector (K : ℝ≥0) :
    ∃ v : E → E, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 0] id ∧ ∀ a, ‖v a‖₊ * K < 1 := by
  let r : ℝ := ((K:ℝ) + 1)⁻¹
  have pos : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:E) := ⟨r/2,r,half_pos pos,half_lt_self pos⟩
  refine ⟨fun a => b a • a, b.contDiff.smul contDiff_id, ?_, fun a => ?_⟩
  · filter_upwards [b.eventuallyEq_one] with a ha
    rw [ha,Pi.one_apply,one_smul,id_eq]
  change ‖b a • a‖₊ * K < 1
  by_cases h : r ≤ dist a 0
  · simp [b.zero_of_le_dist h]
  have l : ‖a‖ < r := by simpa [dist_zero_right] using lt_of_not_ge h
  rw [← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_one,coe_nnNorm,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg b.nonneg]
  calc
    _ ≤ ‖a‖ * (K:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg a) b.le_one) K.coe_nonneg
    _ ≤ ‖a‖ * ((K:ℝ) + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg a)
    _ < 1 := by
      have m := mul_lt_mul_of_pos_right l (by positivity : 0 < (K:ℝ) + 1)
      unfold r at m
      rwa [inv_mul_cancel₀ (by positivity : (K:ℝ) + 1 ≠ 0)] at m

omit [CompleteSpace E] in
/-- Translation holds on a product neighbourhood. The spatial patch
works for all sufficiently small displacements, including all points
in the support of a single mollifier. -/
theorem compact_translation {x : E} {U : Set E} (hu : U ∈ 𝓝 x) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∃ g : E → E ≃ₜ E,
      ContDiff ℝ ∞ (fun p : E × E => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : E × E => (g p.1).symm p.2) ∧
      (∀ a y, y ∉ K → g a y = y) ∧ (∀ y, g 0 y = y) ∧
      ∀ᶠ p : E × E in 𝓝 (0,x), g p.1 p.2 = p.2 + p.1 := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have smooth : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport smooth (by simp)
  obtain ⟨v,dv,ev,hv⟩ := small_vector (E := E) L
  let d := fun a y => b y • v a
  have s : ContDiff ℝ ∞ (uncurry d) := (smooth.comp contDiff_snd).smul (dv.comp contDiff_fst)
  have small (a) : ∃ C < 1, LipschitzWith C (d a) := by
    refine ⟨_,hv a,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [dist_eq_norm,show d a y - d a z = (b y - b z) • v a from (sub_smul _ _ _).symm,
      norm_smul,← dist_eq_norm,NNReal.coe_mul,coe_nnNorm,mul_comm _ ‖v a‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip.dist_le_mul y z) (norm_nonneg _)
  obtain ⟨g,e,inv⟩ := smooth_add_contraction s small
  refine ⟨_,isCompact_closedBall x r,sub,g,?_,inv,?_,?_,?_⟩
  · simp_rw [e]
    exact contDiff_snd.add s
  · intro a y hy
    have h : r < dist y x := lt_of_not_ge hy
    simp only [e,d,b.zero_of_le_dist h.le,zero_smul,add_zero]
  · intro y
    simp [e,d,ev.self_of_nhds]
  · filter_upwards [continuousAt_fst.eventually ev,
      continuousAt_snd.eventually b.eventuallyEq_one] with p ha hy
    simp [e,d,ha,hy]

end Finite
end Kahler
