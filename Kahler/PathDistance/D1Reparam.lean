module

public import Kahler.PathDistance.D1Regularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

/-! # Reparametrizing smooth curves of Kähler potentials

A smooth nondecreasing clock with collars of constancy preserves length.
It need not have a differentiable inverse. The same speed formula with
an absolute derivative also treats time reversal.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  (p : b.DarvasPath ν)

def tangentNorm (t : ℝ) := ∫ x, |p.velocity t x| ∂(p.u t).probability ν

theorem continuous_tangentNorm : ContinuousOn p.tangentNorm (Icc 0 1) :=
  b.continuous_integral_of_joint ν p.rep (fun i => (p.smooth i).of_le (by simp))
    (f := fun t x => |p.velocity t x|) p.continuous.abs

theorem reparam {ρ : ℝ → ℝ} (reg : ContDiff ℝ ∞ ρ) (image : MapsTo ρ (Icc 0 1) (Icc 0 1)) :
    ∃ q : b.DarvasPath ν, q.φ = p.φ ∘ ρ ∧ q.u = p.u ∘ ρ ∧
      q.length = ∫ t in (0:ℝ)..1, p.tangentNorm (ρ t) * |_root_.deriv ρ t| := by
  have smooth (i : κ) :
      ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => p.φ (ρ z.1) (a.e i z.2))
        (Icc (0:ℝ) 1 ×ˢ (a.e i).source) :=
    (p.smooth i).comp (((reg.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      fun _ hz => ⟨image hz.1,hz.2⟩
  let q := of_smooth b ν (p.φ ∘ ρ) (p.u ∘ ρ) (fun _ ht => p.rep _ (image ht)) smooth
  refine ⟨q,rfl,rfl,intervalIntegral.integral_congr ?_⟩
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have d := (reg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
  have vel (x : X) : q.velocity t x = p.velocity (ρ t) x * _root_.deriv ρ t :=
    ((p.deriv _ (image ht) x).comp t d image).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  simp only [vel,abs_mul,integral_mul_const,tangentNorm]
  rfl

theorem reparam_monotone {ρ : ℝ → ℝ} (reg : ContDiff ℝ ∞ ρ)
    (mono : Monotone ρ) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    ∃ q : b.DarvasPath ν, q.φ = p.φ ∘ ρ ∧ q.length = p.length := by
  have image : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun _ ht =>
    ⟨h₀ ▸ mono ht.1, h₁ ▸ mono ht.2⟩
  obtain ⟨q,e,_,len⟩ := p.reparam reg image
  refine ⟨q,e,len.trans ?_⟩
  have ct : ContinuousOn p.tangentNorm (ρ '' uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact p.continuous_tangentNorm.mono image.image_subset
  have sub := intervalIntegral.integral_comp_mul_deriv'
    (fun t _ => (reg.differentiable (by simp) t).hasDerivAt)
    (reg.continuous_deriv (by simp)).continuousOn ct
  simp only [Function.comp_apply,h₀,h₁] at sub
  simp only [abs_of_nonneg mono.deriv_nonneg]
  exact sub

/-- Make a smooth piece constant near each end, preserving its length. -/
theorem flat :
    ∃ q : b.DarvasPath ν, q.φ 0 = p.φ 0 ∧ q.φ 1 = p.φ 1 ∧ q.length = p.length ∧
      (∀ᶠ t in 𝓝 0, q.φ t = q.φ 0) ∧ (∀ᶠ t in 𝓝 1, q.φ t = q.φ 1) := by
  let ρ := fun t : ℝ => Real.smoothTransition (2 * t - 1/2)
  have reg : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have mono : Monotone ρ := fun _ _ h =>
    Real.smoothTransition.monotone (by linarith only [h])
  have h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), ρ t = 0 := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have h₁ : ∀ᶠ t in 𝓝 (1 : ℝ), ρ t = 1 := by
    filter_upwards [lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)] with t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨q,eq,len⟩ := p.reparam_monotone reg mono h₀.self_of_nhds h₁.self_of_nhds
  refine ⟨q,?_,?_,len,?_,?_⟩
  · rw [eq,Function.comp_apply,h₀.self_of_nhds]
  · rw [eq,Function.comp_apply,h₁.self_of_nhds]
  · filter_upwards [h₀] with t ht
    rw [eq,Function.comp_apply,Function.comp_apply,ht,h₀.self_of_nhds]
  · filter_upwards [h₁] with t ht
    rw [eq,Function.comp_apply,Function.comp_apply,ht,h₁.self_of_nhds]

theorem reverse :
    ∃ q : b.DarvasPath ν, q.φ 0 = p.φ 1 ∧ q.φ 1 = p.φ 0 ∧ q.length = p.length := by
  have map : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  obtain ⟨q,e,_,len⟩ := p.reparam (ρ := fun t => 1 - t) (contDiff_const.sub contDiff_id) map
  refine ⟨q,by simp [e],by simp [e],len.trans ?_⟩
  simp only [deriv_const_sub_id,abs_neg,abs_one,mul_one,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero]
  rfl

end Kahler.ComplexCover.Potential.DarvasPath
