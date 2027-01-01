module

public import Kahler.DirichletCompletion
import Kahler.ChartFirstBound

/-! # Local L² estimates for the Dirichlet completion

The zeroth order term uses background probability. The derivative
term uses the moving metric for both its length and its volume. Each
density needs a lower bound only on the given compact chart region.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
  (i : κ) {D : Set (ι → ℂ)} (hd : IsCompact D) (sub : D ⊆ (a.e i).source)

include hd sub in
theorem chart_value_sq_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : X → ℝ, Continuous f →
      (∫ y in D, f (a.e i y) ^ 2 ∂ν) ≤ A * ∫ x, f x ^ 2 ∂b.probability ν := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  refine ⟨1 / δ * (b.volume ν).real univ,
    mul_nonneg (div_nonneg zero_le_one hδ.le) measureReal_nonneg,fun f cf => ?_⟩
  exact b.chart_integral_le ν hd.measurableSet sub zero_le_one hδ lower
    (cf.pow 2) (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun y _ => (one_mul _).symm.le)

include hd sub in
/-- The comparison with the Dirichlet integral includes the square of
the chart speed factor, with the real-to-complex normalization. -/
theorem chart_fderiv_sq_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : X → ℝ, a.Twice f →
      (∫ y in D, ‖fderiv ℝ (f ∘ a.e i) y‖ ^ 2 ∂ν) ≤ A * b.dirichlet ν f := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  obtain ⟨K,_,cmp⟩ := b.chart_fderiv_le_length i hd sub
  refine ⟨K ^ 2 / δ * (b.volume ν).real univ,
    mul_nonneg (div_nonneg (sq_nonneg K) hδ.le) measureReal_nonneg,fun f hf => ?_⟩
  apply b.chart_integral_le ν hd.measurableSet sub (sq_nonneg K) hδ lower
    (b.continuous_gradEnergy hf) (b.gradEnergy_nonneg f) (fun _ _ => sq_nonneg _)
  intro y hy
  have df := ((hf i).contDiffAt ((a.e i).open_source.mem_nhds (sub hy))).differentiableAt
    (by decide)
  exact (pow_le_pow_left₀ (norm_nonneg _) (cmp f y hy df) 2).trans_eq
    ((mul_pow _ _ 2).trans (congrArg (_ * ·) (b.length_energy f _)))

variable [Nonempty X]

theorem testL2_norm_sq (ξ : a.Test) :
    ‖b.testL2 ν ξ‖ ^ 2 = ∫ x, ξ.val x ^ 2 ∂b.probability ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.testL2_ae ν ξ] with x hx
  rw [Real.inner_apply,hx,sq]

include hd sub in
/-- The common constant is independent of the test. It may depend on
both metrics, the chart region and the chosen Haar unit. -/
theorem dirichletCore_chart_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : a.Test,
      (∫ y in D, ξ.val (a.e i y) ^ 2 ∂ν) ≤ C * ‖(b.dirichletCore w ν g).ofTest ξ‖ ^ 2 ∧
      (∫ y in D, ‖fderiv ℝ (ξ.val ∘ a.e i) y‖ ^ 2 ∂ν) ≤
        C * ‖(b.dirichletCore w ν g).ofTest ξ‖ ^ 2 := by
  obtain ⟨A,hA,val⟩ := b.chart_value_sq_bound ν i hd sub
  obtain ⟨B,_,grad⟩ := g.val.chart_fderiv_sq_bound ν i hd sub
  have nn : 0 ≤ max A B := hA.trans (le_max_left _ _)
  refine ⟨max A B,nn,fun ξ => ?_⟩
  rw [b.dirichletCore_norm_sq]
  have v := val ξ.val (a.continuous_val ξ)
  rw [← b.testL2_norm_sq] at v
  have d := g.val.dirichlet_nonneg ν ξ.val
  exact ⟨v.trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right d) (sq_nonneg _) nn),
    (grad ξ.val ξ.property).trans (mul_le_mul (le_max_right _ _)
      (le_add_of_nonneg_left (sq_nonneg _)) d nn)⟩

end Kahler.ComplexCover.Potential
