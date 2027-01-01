module

public import Kahler.ChartIntegralUpper
public import Kahler.ChartFirstBound
public import Kahler.RealEnergy
import Mathlib.Tactic.Positivity

/-! # Transferring a local Sobolev inequality to a metric chart

The local center can be chosen using coordinate measure. The lower
density bound and comparison of differentials are used on the
gradient side only. The constants are chosen before the test.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {i : κ} {Ω : Set (ι → ℂ)}

/-- A local coordinate L¹ bound using only first derivatives of f. -/
theorem chart_integral_fderiv (hc : IsCompact Ω) (sub : Ω ⊆ (a.e i).source) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : X → ℝ, (∀ j, ContDiffOn ℝ 1 (f ∘ a.e j) (a.e j).source) →
      (∫ z in Ω, ‖fderiv ℝ (f ∘ a.e i) z‖ ∂ν) ≤
        A * ∫ x, b.differentialNorm f x ∂b.riemannianProbability := by
  obtain ⟨δ,hδ,lower⟩ := hc.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  obtain ⟨K,hK,cmp⟩ := b.chart_fderiv_le_length i hc sub
  have hs : 0 < Real.sqrt 2 := by positivity
  have nn := mul_nonneg (div_nonneg hK hδ.le)
    (show 0 ≤ (b.volume ν).real univ from measureReal_nonneg)
  refine ⟨_,div_nonneg nn hs.le,fun f hf => ?_⟩
  simp_rw [b.differentialNorm_eq_of_charts le_rfl hf]
  rw [integral_const_mul, ← b.probability_eq_riemannian ν, ← mul_assoc,
    div_mul_cancel₀ _ hs.ne']
  exact b.chart_integral_le ν hc.measurableSet sub hK hδ lower (b.continuous_length hf)
    (b.length_nonneg f) (fun _ _ => norm_nonneg _) fun y hy =>
      cmp f y hy (((hf i).contDiffAt ((a.e i).open_source.mem_nhds (sub hy))).differentiableAt
        one_ne_zero)

/-- Transport an estimate for oscillation around a freely chosen
constant. The left side can be restricted to an inner open chart. -/
theorem local_oscillation_of_chart (hc : IsCompact Ω) (sub : Ω ⊆ (a.e i).source)
    {U : Set X} (hu : MeasurableSet U) (inside : U ⊆ a.e i '' Ω)
    {K : ℝ} (hK : 0 ≤ K) (osc : ∀ F : (ι → ℂ) → ℝ,
      (∀ z ∈ Ω, ContDiffAt ℝ 1 F z) → ∃ c : ℝ,
      (∫ z in Ω, (F z - c)^2 ∂ν) ≤ K * (∫ z in Ω, ‖fderiv ℝ F z‖ ∂ν)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ,
      (∀ j, ContDiffOn ℝ 1 (f ∘ a.e j) (a.e j).source) → Continuous f →
      ∃ c : ℝ, (∫ x in U, (f x - c)^2 ∂b.riemannianProbability) ≤
        C * (∫ x, b.differentialNorm f x ∂b.riemannianProbability)^2 := by
  let : Nonempty X := ⟨a.e i 0⟩
  obtain ⟨D,bd⟩ := hc.bddAbove_image ((b.continuous_density i).mono sub)
  obtain ⟨A,_,grad⟩ := b.chart_integral_fderiv ν hc sub
  have upper (z) (hz : z ∈ Ω) : b.density i z ≤ max 0 D :=
    (bd (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have nn := div_nonneg (le_max_left 0 D) (b.referenceMass_pos ν).le
  refine ⟨_,mul_nonneg nn (mul_nonneg hK (sq_nonneg A)),fun f hf cf => ?_⟩
  obtain ⟨c,hc'⟩ := osc (f ∘ a.e i) fun z hz =>
    (hf i).contDiffAt ((a.e i).open_source.mem_nhds (sub hz))
  have left := b.probability_integral_le_chart ν hc sub (le_max_left 0 D) upper hu inside
    ((cf.sub (continuous_const (y := c))).pow 2) (fun _ => sq_nonneg _)
  rw [b.probability_eq_riemannian ν] at left
  have right := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) (grad f hf) 2
  rw [mul_pow] at right
  refine ⟨c,left.trans ?_⟩
  rw [mul_assoc, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hc'.trans (mul_le_mul_of_nonneg_left right hK)) nn

end Kahler.ComplexCover.Potential
