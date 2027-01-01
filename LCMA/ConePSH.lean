module

public import LCMA.MixedTorus
public import Kahler.Pluripotential.PSHAddition
import Kahler.LocalSubmean
import Kahler.Pluripotential.PSHSubmean
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity of the periodic cone and its products

In the convention Δ = Δ_real / 2, the flat potential is |z|² / 2.
The truncated cone has a lower support 2ℓ − ℓ² at every point of the
closed unit disc, where ℓ is the real part after rotation. Adding the
flat potential makes this support harmonic. This treats the vertex and
the gluing circle without differentiating the cone. Local submeans then
give harmonic comparison on arbitrary discs in the universal cover.
-/
@[expose] public section
noncomputable section

namespace Kahler
open Set Metric Filter InnerProductSpace
open scoped Topology

/-- A local supporting real part suffices even if no single supporting
function works on the whole disc being tested. -/
theorem ContinuousPSHOn.of_plane_support {f : ℂ → ℝ} (cf : Continuous f)
    (support : ∀ x, ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ (g x).re = f x ∧
      ∀ᶠ z in 𝓝 x, (g z).re ≤ f z) : ContinuousPSHOn univ f := by
  refine CircleSubmeanOn.psh ?_ cf.continuousOn
  intro x v r hr _
  let a (z : ℂ) := x + z • v
  have ca : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have cu : Continuous (f ∘ a) := cf.comp ca
  obtain ⟨M,bd⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn cu.continuousOn
  have mid : f x = (f ∘ a) 0 := by simp [a]
  rw [mid]
  refine disc_submean_of_local hr cu.continuousOn.upperSemicontinuousOn bd ?_
  intro y hy
  obtain ⟨g,an,eq,low⟩ := support (a y)
  let G (z : ℂ) := (g (a z)).re
  have harm : HarmonicOnNhd G univ := by
    intro z _
    have ha : AnalyticAt ℂ a z := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    exact ((an _).comp ha).harmonicAt_re
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hy) (ca.continuousAt.eventually low))
  refine ⟨s,hs,(sub.trans inter_subset_left).trans ball_subset_closedBall,?_⟩
  have mean : Real.circleAverage G y s = G y :=
    (harm.mono (subset_univ (closedBall y |s|))).circleAverage_eq
  calc
    (f ∘ a) y = G y := eq.symm
    _ = Real.circleAverage G y s := mean.symm
    _ ≤ _ := Real.circleAverage_mono
      (harm.continuousOn.mono (subset_univ _)).circleIntegrable'
      cu.continuousOn.circleIntegrable' fun z hz => (sub (sphere_subset_closedBall
        (by rwa [abs_of_pos hs] at hz))).2

/-- Coordinate projections can vanish on nonconstant test lines. The
submean formulation allows those constant discs without an extra case. -/
theorem ContinuousPSHOn.coordinate {ι : Type*} [Fintype ι] (i : ι)
    {f : ℂ → ℝ} (h : ContinuousPSHOn univ f) :
    ContinuousPSHOn univ (fun x : ι → ℂ => f (x i)) := by
  refine CircleSubmeanOn.psh ?_ ((continuousOn_univ.mp h.cont).comp (continuous_apply i)).continuousOn
  intro x v r hr _
  exact h.circleSubmean (x i) (v i) r hr (fun _ _ => mem_univ _)

end Kahler

namespace LCMA.MixedStrictness
open Kahler MeasureTheory Metric Set SmallQuotientBall Filter
open scoped ComplexConjugate Topology

variable {Γ : AddSubgroup ℂ}
local notation "q" => QuotientAddGroup.mk' Γ

theorem cone_range (x : ℂ ⧸ Γ) : cone x ∈ Icc (0:ℝ) 1 := by
  have lo : 0 ≤ min ‖x‖ 1 := by positivity
  have hi := min_le_right ‖x‖ (1:ℝ)
  unfold cone profile
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (1 - min ‖x‖ 1)]⟩

private theorem profile_support {t r : ℝ} (h : t ≤ r) :
    profile t ≤ profile (min r 1) := by
  unfold profile
  rcases le_total r 1 with hr | hr
  · rw [min_eq_left hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-r-t by linarith)]
  rw [min_eq_right hr]
  nlinarith [sq_nonneg (1-t)]

private theorem rotate (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, by rw [div_mul_cancel₀ _ hz, Complex.ofReal_re]⟩
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

/-- Affine tangent of the flat potential at a. -/
private def tangent (a w : ℂ) : ℂ := conj a * w - (↑(‖a‖ ^ 2 / 2 : ℝ) : ℂ)

private theorem tangent_re (a w : ℂ) :
    (tangent a w).re = ‖w‖^2 / 2 - ‖w-a‖^2 / 2 := by
  simp only [tangent, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, Complex.sub_im]
  ring

private def supportPoly (a u w : ℂ) : ℂ :=
  tangent a w + (2 * (u * (w-a)) - (↑(1/2 : ℝ) : ℂ) * (u * (w-a))^2)

private theorem supportPoly_re (a w : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    (supportPoly a u w).re = ‖w‖^2 / 2 + profile (u * (w-a)).re := by
  have eq : ‖w-a‖ = ‖u * (w-a)‖ := by rw [norm_mul,hu,one_mul]
  rw [supportPoly, Complex.add_re, tangent_re,eq]
  generalize u * (w-a) = z
  rw [Complex.sq_norm z, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, profile, pow_two]
  ring

private theorem tangent_analytic (a z : ℂ) : AnalyticAt ℂ (tangent a) z :=
  (analyticAt_const.mul analyticAt_id).sub analyticAt_const

/-- The lower support at a point of the closed unit disc works on
a neighbourhood in the full plane, even on the gluing circle. -/
theorem cone_support_at (chart : Chart Γ 1) (x : ℂ ⧸ Γ) (z : ℂ) :
    ∃ g : ℂ → ℂ, (∀ w, AnalyticAt ℂ g w) ∧ (g z).re = ‖z‖^2 / 2 + cone (x + q z) ∧
      ∀ᶠ w in 𝓝 z, (g w).re ≤ ‖w‖^2 / 2 + cone (x + q w) := by
  rcases le_or_gt ‖x + q z‖ 1 with hz | hz
  · obtain ⟨y,hy,small⟩ := SmallQuotientBall.lift Γ
      (show x + q z ∈ ball 0 2 by rw [mem_ball, dist_zero_right]; linarith)
    let a := z - y
    have qa (w : ℂ) : q (w-a) = x + q w := by
      rw [show a = z - y from rfl,map_sub,map_sub,show q y = x + q z from hy]
      abel
    have near (w : ℂ) (hw : ‖w-a‖ < 3 * 1) : ‖x + q w‖ = ‖w-a‖ := by
      have norm : ‖q (w-a)‖ = ‖w-a‖ := chart _ hw
      rwa [qa] at norm
    have h : ‖z-a‖ < 3 * 1 := by rw [show z-a = y from sub_sub_cancel _ _]; linarith
    obtain ⟨u,hu,dir⟩ := rotate (z-a)
    refine ⟨supportPoly a u, ?_, ?_, ?_⟩
    · intro w
      have d : AnalyticAt ℂ (fun t => u * (t-a)) w :=
        analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
      exact (tangent_analytic a w).add
        ((analyticAt_const.mul d).sub (analyticAt_const.mul (d.pow 2)))
    · rw [supportPoly_re _ _ hu,dir,cone,min_eq_left hz,near z h]
    · have c : Continuous (fun w : ℂ => ‖w-a‖) := (continuous_id.sub continuous_const).norm
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with w hw
      rw [supportPoly_re _ _ hu, cone, near w hw]
      apply add_le_add le_rfl
      apply profile_support
      exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,hu,one_mul])
  have outside (w : ℂ) (h : 1 < ‖x + q w‖) : cone (x + q w) = 1 := by
    rw [cone,min_eq_right h.le,profile]
    norm_num
  refine ⟨fun w => tangent z w + 1, fun w => (tangent_analytic z w).add analyticAt_const,
    by rw [Complex.add_re, tangent_re, Complex.one_re, outside z hz, sub_self,
      norm_zero]; ring,?_⟩
  have c : Continuous (fun w => ‖x + q w‖) := (continuous_const.add QuotientAddGroup.continuous_mk).norm
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  rw [Complex.add_re, tangent_re, Complex.one_re, outside w hw]
  linarith [sq_nonneg ‖w-z‖]

/-- Relative PSH on the quotient in the standard flat trivialization.
The background and the test discs live on the universal cover. -/
theorem cone_psh_at (chart : Chart Γ 1) (x : ℂ ⧸ Γ) :
    ContinuousPSHOn univ (fun z : ℂ => ‖z‖^2 / 2 + cone (x + q z)) := by
  refine ContinuousPSHOn.of_plane_support ?_ (cone_support_at chart x)
  have c : Continuous (fun w => ‖x + q w‖) := (continuous_const.add QuotientAddGroup.continuous_mk).norm
  unfold cone profile
  exact ((continuous_norm.pow 2).div_const _).add
    ((continuous_const.mul (c.min continuous_const)).sub ((c.min continuous_const).pow 2))

theorem cone_support (chart : Chart Γ 1) (z : ℂ) :
    ∃ g : ℂ → ℂ, (∀ w, AnalyticAt ℂ g w) ∧ (g z).re = ‖z‖^2 / 2 + cone (q z) ∧
      ∀ᶠ w in 𝓝 z, (g w).re ≤ ‖w‖^2 / 2 + cone (q w) := by
  simpa only [zero_add] using cone_support_at chart 0 z

theorem cone_psh (chart : Chart Γ 1) :
    ContinuousPSHOn univ (fun z : ℂ => ‖z‖^2 / 2 + cone (q z)) := by
  simpa only [zero_add] using cone_psh_at chart 0

private theorem background_psh : ContinuousPSHOn univ (fun z : ℂ => ‖z‖^2 / 2) := by
  refine ContinuousPSHOn.of_plane_support (by fun_prop) ?_
  intro x
  refine ⟨tangent x,tangent_analytic x,by rw [tangent_re,sub_self,norm_zero]; ring,?_⟩
  exact Eventually.of_forall fun z => by rw [tangent_re]; linarith [sq_nonneg ‖z-x‖]

variable {ι : Type*} [Fintype ι]

/-- The same relative PSH assertion on a product of flat complex tori.
Only the selected factor has a radial singularity. -/
theorem cone_product_psh_at (chart : Chart Γ 1) (x : ℂ ⧸ Γ) (i : ι) :
    ContinuousPSHOn univ (fun z : ι → ℂ => (∑ j, ‖z j‖^2 / 2) + cone (x + q (z i))) := by
  classical
  have aux (S : Finset ι) : ContinuousPSHOn univ (fun z : ι → ℂ =>
      (∑ j ∈ S, ‖z j‖^2 / 2) + (‖z i‖^2 / 2 + cone (x + q (z i)))) := by
    induction S using Finset.induction_on with
    | empty => simpa using (cone_psh_at chart x).coordinate i
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj, add_assoc]
      exact (background_psh.coordinate j).add ih
  simpa only [← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)] using
    aux (Finset.univ.erase i)

theorem cone_product_psh (chart : Chart Γ 1) (i : ι) :
    ContinuousPSHOn univ (fun z : ι → ℂ => (∑ j, ‖z j‖^2 / 2) + cone (q (z i))) := by
  simpa only [zero_add] using cone_product_psh_at chart 0 i

/-- In particular every smooth upper test has nonnegative Levi form. -/
theorem cone_product_levi_at [DecidableEq ι] (chart : Chart Γ 1) (x : ℂ ⧸ Γ) (i : ι) :
    LeviUpperTest univ (fun z : ι → ℂ => (∑ j, ‖z j‖^2 / 2) + cone (x + q (z i))) :=
  (cone_product_psh_at chart x i).levi isOpen_univ

theorem cone_product_levi [DecidableEq ι] (chart : Chart Γ 1) (i : ι) :
    LeviUpperTest univ (fun z : ι → ℂ => (∑ j, ‖z j‖^2 / 2) + cone (q (z i))) :=
  (cone_product_psh chart i).levi isOpen_univ

/-- The first eigenvalue of the relative form is nonnegative off the
single vertex. Its arbitrary assigned value at the vertex does not
contribute to the weak equation. -/
theorem forcing_nonneg_ae [IsClosed (Γ : Set ℂ)] [MeasurableSpace (ℂ ⧸ Γ)]
    [BorelSpace (ℂ ⧸ Γ)] [CompactSpace (ℂ ⧸ Γ)]
    {μ : Measure (ℂ ⧸ Γ)} [μ.IsAddHaarMeasure] (chart : Chart Γ 1) :
    ∀ᵐ x ∂μ, 0 ≤ 1 + forcing x := by
  have : NullSingletonClass μ := null_singleton Γ volume μ chart one_pos
  filter_upwards [μ.ae_ne 0] with x hx
  unfold forcing
  by_cases h : x ∈ ball 0 1
  · rw [indicator_of_mem h]
    rw [mem_ball,dist_zero_right] at h
    have pos := norm_pos_iff.mpr hx
    linarith [(one_le_inv₀ pos).mpr h.le]
  rw [indicator_of_notMem h]
  norm_num

end LCMA.MixedStrictness
