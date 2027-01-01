module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Ring

/-! # The endpoint Sobolev inequality on a square

Choose a horizontal and a vertical line whose integrals of the gradient
bound are no larger than average. Use the value at their intersection
as the additive constant. The two paths along coordinate lines give
separate bounds in x and y, so their product integrates by Fubini.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

namespace SquareSobolev

/-- Integrate along either coordinate line, in either orientation. -/
private theorem line {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g D) (hd : ∀ z ∈ D, ‖fderiv ℝ f z‖ ≤ g z)
    (diff : ∀ z ∈ D, DifferentiableAt ℝ f z)
    {a b : ℝ} (γ : ℝ → ℝ × ℝ) (v : ℝ × ℝ)
    (inside : MapsTo γ (Icc a b) D) (vel : ∀ t, HasDerivAt γ v t) (unit : ‖v‖ = 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f (γ x) - f (γ y)| ≤ ∫ t in Icc a b, g (γ t) := by
  have cg : ContinuousOn (g ∘ γ) (Icc a b) :=
    hg.comp (fun t _ => (vel t).continuousAt.continuousWithinAt) inside
  have df (t : ℝ) (ht : t ∈ Icc a b) :=
    (diff _ (inside ht)).hasFDerivAt.comp_hasDerivAt t (vel t)
  have nonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] g ∘ γ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_nonneg _).trans (hd _ (inside ht))
  have forward (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      |f (γ t) - f (γ s)| ≤ ∫ w in Icc a b, g (γ w) := by
    have sub := Icc_subset_Icc hs.1 ht.2
    have sub' := Ioo_subset_Icc_self.trans sub
    have bound : ‖(f ∘ γ) t - (f ∘ γ) s‖ ≤ ∫ w in s..t, (g ∘ γ) w := by
      refine norm_sub_le_integral_of_norm_deriv_le_of_le hst
        (fun w hw => (df w (sub hw)).continuousAt.continuousWithinAt)
        (fun w hw => (df w (sub' hw)).differentiableAt.differentiableWithinAt)
        (ae_of_all _ fun w hw => ?_) ((cg.mono sub).intervalIntegrable_of_Icc hst)
      rw [(df w (sub' hw)).deriv]
      exact ((fderiv ℝ f (γ w)).le_opNorm v).trans (by
        rw [unit, mul_one]
        exact hd _ (inside (sub' hw)))
    rw [Real.norm_eq_abs, intervalIntegral.integral_of_le hst,
      ← integral_Icc_eq_integral_Ioc] at bound
    exact bound.trans (setIntegral_mono_set (cg.integrableOn_compact isCompact_Icc)
      nonneg (Filter.Eventually.of_forall fun _ h => sub h))
  rcases le_total y x with h | h
  · exact forward y x hy hx h
  · rw [abs_sub_comm]
    exact forward x y hx hy h

/-- Select one line of at most average cost. Adding the same average
to each line costs exactly one more copy of the total integral. -/
private theorem average {a r G : ℝ} (hr : 0 < r) {h : ℝ → ℝ}
    (hi : IntegrableOn h (Icc a (a+r))) (total : (∫ t in Icc a (a+r), h t) = G) :
    (∃ x ∈ Icc a (a+r), h x ≤ G / r) ∧
      IntegrableOn (fun x => h x + G / r) (Icc a (a+r)) ∧
      (∫ x in Icc a (a+r), h x + G / r) = 2 * G := by
  have pos : 0 < volume (Icc a (a+r)) := by
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hr
  have fin : volume (Icc a (a+r)) < ⊤ := isCompact_Icc.measure_lt_top
  have len : volume.real (Icc a (a+r)) = r := by
    rw [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hr.le]
  have hc : IntegrableOn (fun _ => G / r) (Icc a (a+r)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine ⟨?_,hi.add hc,?_⟩
  · obtain ⟨x,hx,le⟩ := exists_le_setAverage pos.ne' fin.ne hi
    rw [setAverage_eq, len, total, smul_eq_mul, inv_mul_eq_div] at le
    exact ⟨x,hx,le⟩
  · rw [integral_add hi hc, total, setIntegral_const, len, smul_eq_mul,
      mul_div_cancel₀ _ hr.ne', two_mul]

end SquareSobolev

/-- The W¹,¹ to L² inequality modulo constants on a translated square.
The constant is independent of the side length. -/
theorem square_sobolev {a b r : ℝ} (hr : 0 < r) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a (a+r) ×ˢ Icc b (b+r)))
    (hg : ContinuousOn g (Icc a (a+r) ×ˢ Icc b (b+r)))
    (hd : ∀ z ∈ Icc a (a+r) ×ˢ Icc b (b+r), ‖fderiv ℝ f z‖ ≤ g z)
    (diff : ∀ z ∈ Icc a (a+r) ×ˢ Icc b (b+r), DifferentiableAt ℝ f z) :
    ∃ c : ℝ, (∫ z in Icc a (a+r) ×ˢ Icc b (b+r), (f z - c)^2) ≤
      4 * (∫ z in Icc a (a+r) ×ˢ Icc b (b+r), g z)^2 := by
  let I := Icc a (a+r)
  let J := Icc b (b+r)
  let A (y : ℝ) := ∫ x in I, g (x,y)
  let B (x : ℝ) := ∫ y in J, g (x,y)
  let G := ∫ z in I ×ˢ J, g z
  have compact : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have ig : Integrable g ((volume.restrict I).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hg.integrableOn_compact compact
  have totA : (∫ y in J, A y) = G := by
    rw [show (∫ y in J, A y) = _ from (integral_prod_symm _ ig).symm,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have totB : (∫ x in I, B x) = G := by
    rw [show (∫ x in I, B x) = _ from (integral_prod _ ig).symm,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨⟨t,ht,at'⟩,ia,sumA⟩ := SquareSobolev.average hr ig.integral_prod_right totA
  obtain ⟨⟨s,hs,bs⟩,ib,sumB⟩ := SquareSobolev.average hr ig.integral_prod_left totB
  have row (y) (hy : y ∈ J) (x) (hx : x ∈ I) :
      |f (x,y) - f (s,y)| ≤ A y :=
    SquareSobolev.line hg hd diff (fun u => (u,y)) (1,0)
      (fun _ h => ⟨h,hy⟩) (fun u => (hasDerivAt_id u).prodMk (hasDerivAt_const u y))
      (by simp [Prod.norm_def]) hx hs
  have col (x) (hx : x ∈ I) (y) (hy : y ∈ J) :
      |f (x,y) - f (x,t)| ≤ B x :=
    SquareSobolev.line hg hd diff (fun u => (x,u)) (0,1)
      (fun _ h => ⟨hx,h⟩) (fun u => (hasDerivAt_const u x).prodMk (hasDerivAt_id u))
      (by simp [Prod.norm_def]) hy ht
  refine ⟨f (s,t),?_⟩
  calc
    _ ≤ ∫ z in I ×ˢ J, (B z.1 + G/r) * (A z.2 + G/r) := by
      refine setIntegral_mono_on
        (((hf.continuousOn.sub continuousOn_const).pow 2).integrableOn_compact compact)
        ?_ (measurableSet_Icc.prod measurableSet_Icc) ?_
      · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact ib.mul_prod ia
      · rintro ⟨x,y⟩ ⟨hx,hy⟩
        have hB := (abs_sub_le (f (x,y)) (f (x,t)) (f (s,t))).trans
          (add_le_add (col x hx y hy) ((row t ht x hx).trans at'))
        have hA := (abs_sub_le (f (x,y)) (f (s,y)) (f (s,t))).trans
          (add_le_add (row y hy x hx) ((col s hs y hy).trans bs))
        rw [← sq_abs, sq]
        exact mul_le_mul hB hA (abs_nonneg _) ((abs_nonneg _).trans hB)
    _ = 4 * G^2 := by
      rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul (fun x => B x + G/r)
        (fun y => A y + G/r), sumA, sumB]
      ring

end Kahler
