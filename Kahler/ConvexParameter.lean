module

public import Kahler.JointStrong
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # Parameter families on convex sets with boundary

A joint derivative taken within the parameter set still gives local Lipschitz
control on fixed-parameter slices. Conversely, a continuous field of candidate
parameter derivatives can be integrated on segments, including at endpoints.
-/
@[expose] public section
namespace Kahler
open Set Filter Function Metric AffineMap MeasureTheory
open scoped Topology

variable {P W B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {U : Set P} {V : Set W}

namespace Little
variable {β : ℝ} {f : P → W → B}

theorem FamilyAt.of_contDiffOn (hb : 0 < β) (lt : β < 1) (cv : Convex ℝ U) (op : IsOpen V)
    (h : ContDiffOn ℝ 1 (uncurry f) (U ×ˢ V)) (p : U) {x : W} (hx : x ∈ V) :
    FamilyAt β (fun b : U => f b.val) p x := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  have joint := h.mono (prod_mono (Subset.rfl : U ⊆ U) sub)
  have reg := joint (p.val,x) ⟨p.property,mem_ball_self hδ⟩
  have near : Tendsto (fun q : U × W => (q.1.val,q.2)) (𝓝 (p,x))
      (𝓝[U ×ˢ ball x δ] (p.val,x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd |>.continuousAt,?_⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds (ball_mem_nhds x hδ)] with q hq
    exact ⟨q.1.property,hq⟩
  refine FamilyAt.of_lip hb lt (reg.continuousWithinAt.tendsto.comp near) ?_
  obtain ⟨K,s,hs,lip⟩ := reg.exists_lipschitzOnWith (cv.prod (convex_ball x δ))
  refine ⟨K,?_⟩
  filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (p,x,x)) (near hs),
    ((continuous_fst.prodMk continuous_snd.snd).tendsto (p,x,x)) (near hs)] with q h₁ h₂
  have bound := lip.dist_le_mul (q.1.val,q.2.1) h₁ (q.1.val,q.2.2) h₂
  simpa only [uncurry,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using bound

theorem JetFamilyAt.of_contDiffOn (hb : 0 < β) (lt : β < 1) (cv : Convex ℝ U) (op : IsOpen V)
    (h : ContDiffOn ℝ 3 (uncurry f) (U ×ˢ V)) (p : U) {x : W} (hx : x ∈ V) :
    JetFamilyAt β (fun b : U => f b.val) p x := by
  have d : ContDiffOn ℝ (1+1) (uncurry fun b => fderiv ℝ (f b)) (U ×ˢ V) :=
    (h.of_le (show (1 : WithTop ℕ∞)+1+1 ≤ 3 by norm_num)).fderiv_right op
  refine ⟨?_,FamilyAt.of_contDiffOn hb lt cv op (h.of_le (by norm_num)) p hx,
    FamilyAt.of_contDiffOn hb lt cv op (d.of_le (by norm_num)) p hx,
    FamilyAt.of_contDiffOn (f := fun b => fderiv ℝ (fderiv ℝ (f b)))
      hb lt cv op (d.fderiv_right op) p hx⟩
  filter_upwards [continuousAt_snd.eventually (op.eventually_mem hx)] with q hq
  have reg : ContDiffOn ℝ 3 (f q.1.val) V :=
    h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨q.1.property,hy⟩)
  exact (reg.contDiffAt (op.mem_nhds hq)).of_le (by norm_num)

end Little

namespace ComplexCover.Coordinates

variable {I κ X E F : Type*}
    [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Little.Realization X F}
    (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i))

include c lip

/-- Lift a family on an arbitrary parameter subspace without imposing
regularity or prescribing values outside it. -/
theorem lift_family_on {A : Type*} [TopologicalSpace A] {U : Set A} {f : A → X → ℝ}
    (h : ∀ i (p : U) z, z ∈ (a.e i).source →
      Little.JetFamilyAt r.β (fun q : U => fun y => f q.val (a.e i y)) p z) :
    ∃ v : A → E, ContinuousOn v U ∧ ∀ p ∈ U, ∀ x, r.ev x (ι (v p)) = f p x := by
  obtain ⟨u,cu,e⟩ := c.lift_family lip (f := fun q : U => f q.val) h
  refine ⟨Subtype.val.extend u 0,continuousOn_iff_continuous_domRestrict.mpr
    (cu.congr fun q => (Subtype.val_injective.extend_apply u 0 q).symm),fun p hp x => ?_⟩
  rw [Subtype.val_injective.extend_apply u 0 ⟨p,hp⟩]
  exact e ⟨p,hp⟩ x

/-- A continuous lift to the strong space, including at boundary parameters. -/
theorem lift_joint_on
    (cv : Convex ℝ U) {f : P → X → ℝ}
    (h : ∀ i, ContDiffOn ℝ 3 (fun q : P × (I → ℂ) => f q.1 (a.e i q.2))
      (U ×ˢ (a.e i).source)) :
    ∃ v : P → E, ContinuousOn v U ∧ ∀ p ∈ U, ∀ x, r.ev x (ι (v p)) = f p x :=
  c.lift_family_on lip fun i p _ hx =>
    Little.JetFamilyAt.of_contDiffOn (f := fun q z => f q (a.e i z))
      r.pos r.lt cv (a.e i).open_source (h i) p hx

end ComplexCover.Coordinates

/-- Recover the strong derivative at a boundary point using only evaluations
and the continuous candidate derivative. Convexity keeps the whole secant
within the given domain. -/
theorem hasFDerivWithinAt_of_eval {X : Type*} [CompleteSpace W] [CompleteSpace B]
    (ev : X → W →L[ℝ] B) (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
    {f : P → W} {D : P → P →L[ℝ] W} (cv : Convex ℝ U) (hd : ContinuousOn D U)
    (point : ∀ p ∈ U, ∀ x, HasFDerivWithinAt (fun b => ev x (f b)) ((ev x).comp (D p)) U p)
    {p : P} (hp : p ∈ U) : HasFDerivWithinAt f (D p) U p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hd p hp).preimage_mem_nhdsWithin (ball_mem_nhds _ hε))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr),self_mem_nhdsWithin] with q hq hu
  let L (t : ℝ) := D (lineMap p q t) (q - p)
  have maps : MapsTo (lineMap p q) (Icc (0:ℝ) 1) U := fun _ ht => cv.lineMap_mem hp hu ht
  have path := (lineMap p q).differentiable.continuous.continuousOn (s := Icc (0:ℝ) 1)
  have c : ContinuousOn L (Icc 0 1) := (hd.comp path maps).clm_apply continuousOn_const
  have int : IntervalIntegrable L volume 0 1 := c.intervalIntegrable_of_Icc zero_le_one
  have secant : f q - f p = ∫ t in (0:ℝ)..1, L t := by
    apply sep
    intro x
    have der (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ => ev x (f (lineMap p q s))) (ev x (L t)) t :=
      ((point _ (maps (Ioo_subset_Icc_self ht)) x).comp_hasDerivWithinAt t
        hasDerivAt_lineMap.hasDerivWithinAt maps).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((show ContinuousOn (fun b => ev x (f b)) U from
        fun b hb => (point b hb x).continuousWithinAt).comp path maps)
      der ((ev x).continuous.comp_continuousOn c |>.intervalIntegrable_of_Icc zero_le_one)
    rw [map_sub, ← (ev x).intervalIntegral_comp_comm int]
    simpa only [comp_apply,lineMap_apply_one,lineMap_apply_zero] using e.symm
  have bound (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖L t - D p (q-p)‖ ≤ ε * ‖q-p‖ := by
    rw [uIoc_of_le zero_le_one] at ht
    have h := Ioc_subset_Icc_self ht
    have near := sub ⟨(convex_ball p r).lineMap_mem (mem_ball_self hr) hq h,maps h⟩
    have le : ‖D (lineMap p q t) - D p‖ ≤ ε := by rw [← dist_eq_norm]; exact (mem_ball.mp near).le
    exact ((D (lineMap p q t) - D p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  rw [secant]
  simpa only [intervalIntegral.integral_sub int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const bound

end Kahler
