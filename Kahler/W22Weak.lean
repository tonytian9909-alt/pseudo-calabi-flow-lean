module

public import Kahler.W22Energy
public import Kahler.ChartTestSecond
import Kahler.ChartSecondBound
import Kahler.GradientChartIntegral
import Kahler.CoverPartition
import Kahler.LichnerowiczBound
import Mathlib.Tactic.Linarith

/-! # From the background W²,² completion to local weak second derivatives

A single moving-frame estimate controls all the tests on a fixed compact
chart region. Closedness identifies the limit with the derivative of the
very same one-form as in the energy completion.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)
local notation "μ" => b.probability ν

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X] in
theorem continuous_normalHessianSq (z : a.Test4) : Continuous (b.normalHessianSq z.val) := by
  rw [show b.normalHessianSq z.val = fun x =>
    2 * (b.pureHessian z.val x + b.hessianPair z.val z.val x) from
      funext (b.normalHessianSq_eq (Test4.twice z))]
  exact continuous_const.mul ((b.continuous_pureHessian z).add (b.continuous_hessianPair z z))

theorem integral_hessian_grad_le (z : a.Test4) :
    (∫ x, b.normalHessianSq z.val x + b.gradEnergy z.val x ∂μ) ≤ ‖b.toW22 ν z‖ ^ 2 := by
  have int {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (int (b.continuous_normalHessianSq z))
    (int (b.continuous_gradEnergy (Test4.twice z))), b.norm_toW22, b.sobolevW22_sq]
  have nn : 0 ≤ ∫ x, z.val x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have d := b.dirichlet_nonneg ν z.val
  unfold dirichlet at d ⊢
  linarith

/-- Both geometric constants are chosen on the closure before the test. -/
theorem chart_second_differential_bound :
    ∃ A : ℝ, ∀ z : a.Test4,
      ‖testSecondDifferential ν i op hd sub z‖ ≤ A * ‖b.toW22 ν z‖ := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  obtain ⟨K,hK,cap⟩ := b.chart_second_bound i hd sub
  have nn := mul_nonneg (div_nonneg hK hδ.le)
    (show 0 ≤ (b.volume ν).real univ from measureReal_nonneg)
  refine ⟨Real.sqrt (K / δ * (b.volume ν).real univ),fun z => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [testSecondDifferential_norm_sq, mul_pow, Real.sq_sqrt nn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.integral_hessian_grad_le ν z) nn)
  exact b.chart_integral_le ν op.measurableSet (subset_closure.trans sub) hK hδ
    (fun y hy => lower y (subset_closure hy))
    ((b.continuous_normalHessianSq z).add (b.continuous_gradEnergy (Test4.twice z)))
    (fun x => add_nonneg (b.normalHessianSq_nonneg _ x) (b.gradEnergy_nonneg _ x))
    (fun _ _ => sq_nonneg _) (fun y hy => cap z y (subset_closure hy))

def chartSecond (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ (a.e i).source) :
    b.W22 ν →L[ℝ] Lp (W →L[ℝ] W →L[ℝ] ℝ) 2 (ν.restrict U) :=
  (testSecondDifferential ν i op hd sub).extendOfNorm (b.toW22 ν)

theorem chartSecond_test (z : a.Test4) :
    b.chartSecond ν i op hd sub (b.toW22 ν z) = testSecondDifferential ν i op hd sub z :=
  LinearMap.extendOfNorm_eq (b.denseRange_toW22 ν)
    (b.chart_second_differential_bound ν i op hd sub) z

theorem weak_chartSecond (u : b.W22 ν) :
    HasWeakSecondOn ν U (b.chartDifferential w ν b.origin i op hd sub (b.w22ToEnergy w ν u))
      (b.chartSecond ν i op hd sub u) := by
  let D := (b.chartDifferential w ν b.origin i op hd sub).comp (b.w22ToEnergy w ν)
  let B := b.chartSecond ν i op hd sub
  have weak : ∀ x : b.W22 ν, HasWeakSecondOn ν U (D x) (B x) := by
    refine isClosed_property (b.denseRange_toW22 ν)
      ((isClosed_hasWeakSecondOn ν U).preimage (D.continuous.prodMk B.continuous)) ?_
    intro z
    dsimp only [D, B, ContinuousLinearMap.comp_apply]
    rw [b.w22ToEnergy_test, b.chartDifferential_ofTest, b.chartSecond_test]
    exact (weak_testSecondDifferential ν i op sub z).congr
      (testDifferential_ae ν i op hd sub (test4ToTest a z)).symm
      (testSecondDifferential_ae ν i op hd sub z).symm
  exact weak u

/-- The local conclusion holds for every representative of the same global value. -/
theorem chartW22_of_w22 (u : b.W22 ν) {f : X → ℝ} (hf : b.w22ToL2 ν u =ᵐ[μ] f) :
    a.ChartW22 ν f := by
  intro i U op hd sub
  obtain ⟨P,eq⟩ := b.chartL2Pull ν i op hd sub
  have val := b.chart_ae ν i op hd sub hf
  let w := a.cutoffs
  have first := b.weak_chartDifferential w ν b.origin i op hd sub (b.w22ToEnergy w ν u)
  rw [b.inclusion_w22ToEnergy] at first
  exact ⟨(Lp.memLp (P (b.w22ToL2 ν u))).ae_eq ((eq _).trans val), _, Lp.memLp _,
    first.congr val Filter.EventuallyEq.rfl, _, Lp.memLp _, b.weak_chartSecond w ν i op hd sub u⟩

end Kahler.ComplexCover.Potential
