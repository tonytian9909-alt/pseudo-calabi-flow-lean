module

public import Kahler.TraceL2
public import Kahler.FormFramePair
public import Kahler.LinearGraphLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Kahler.ChartLimit

/-! # Strong Lᵖ closure of the complex Hessian and its trace

Convergence of Laplacians forces convergence of all weighted Hermitian
coefficients as soon as the test estimate is available. The same constant
works on the closure. Its tensor has the prescribed trace almost everywhere.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

/-- Compute a finite moment using an arbitrary representative. -/
theorem lp_moment_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {f : Lp E q μ}
    {g : X → E} (e : ⇑f =ᵐ[μ] g) :
    ‖f‖ ^ q.toReal = ∫ x, ‖g x‖ ^ q.toReal ∂μ := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [Lp.norm_def, eLpNorm_congr_ae e, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hq₀ hq ((Lp.aestronglyMeasurable f).congr e),
    Real.rpow_inv_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (ENNReal.toReal_pos hq₀ hq).ne']

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem norm_rpow_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure μ] (hq : q ≠ ∞) (f : C(X,E)) :
    ‖ContinuousMap.toLp q μ ℝ f‖ ^ q.toReal = ∫ x, ‖f x‖ ^ q.toReal ∂μ :=
  lp_moment_of_ae hq (f.coeFn_toLp _)

namespace ComplexCover.Form

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {a : ComplexCover ι κ X} {G : a.Form} (hp : G.Positive)
local notation "V" => EuclideanSpace ℂ (κ × ι × ι)

section Finite
variable [IsFiniteMeasure μ]

def Positive.hessianLp (hp : G.Positive) (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : a.Test4 →ₗ[ℝ] Lp V q μ :=
  (ContinuousMap.toLp q μ ℝ).toLinearMap.comp hp.frame_test

def Positive.traceLp (hp : G.Positive) (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : a.Test4 →ₗ[ℝ] Lp ℝ q μ :=
  (ContinuousMap.toLp q μ ℝ).toLinearMap.comp (hp.contract G)

theorem Positive.hessianLp_ae (z : a.Test4) :
    hp.hessianLp μ q z =ᵐ[μ] hp.frame_test z :=
  ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℝ) μ (hp.frame_test z)

omit [Fintype κ] in
theorem Positive.traceLp_ae (z : a.Test4) :
    hp.traceLp μ q z =ᵐ[μ] G.traceTest z :=
  ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℝ) μ (hp.contract G z)

theorem Positive.hessianLp_moment (hq : q ≠ ∞) (z : a.Test4) :
    ‖hp.hessianLp μ q z‖ ^ q.toReal =
      ∫ x, Real.sqrt (G.pair (testHess z) (testHess z) x) ^ q.toReal ∂μ := by
  refine (norm_rpow_toLp hq (hp.frame (testHess z))).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [← hp.frame_norm_sq, Real.sqrt_sq (norm_nonneg _)]

variable {C : ℝ}

theorem HessianBound.lp (h : G.HessianBound μ q.toReal C) (hp : G.Positive)
    (hq : q ≠ ∞) (hc : 0 ≤ C) (z : a.Test4) :
    ‖hp.hessianLp μ q z‖ ≤ C * ‖hp.traceLp μ q z‖ := by
  have pos := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) pos).mp
  rw [Real.mul_rpow hc (norm_nonneg _), hp.hessianLp_moment hq z]
  change _ ≤ _ * ‖ContinuousMap.toLp q μ ℝ (hp.contract G z)‖ ^ q.toReal
  rw [norm_rpow_toLp hq]
  simp only [Real.norm_eq_abs]
  exact h z

/-- A single subsequence realizes both pointwise limits. -/
theorem Positive.trace_of_limit {z : ℕ → a.Test4} {η : Lp ℝ q μ} {D : Lp V q μ}
    (h : Tendsto (hp.traceLp μ q ∘ z) atTop (𝓝 η))
    (k : Tendsto (hp.hessianLp μ q ∘ z) atTop (𝓝 D)) :
    ∀ᵐ x ∂μ, ⟪hp.frame G x, D x⟫ = η x := by
  refine ae_closedRelation_of_tendstoLp (e := id) (fun _ e => e) h k
    (fun x t D => ⟪hp.frame G x, D⟫ = t) (ae_of_all _ fun x =>
      isClosed_eq (continuous_const.inner continuous_snd) continuous_fst) ?_
  intro j
  filter_upwards [hp.hessianLp_ae (μ := μ) (q := q) (z j),
    hp.traceLp_ae (μ := μ) (q := q) (z j)] with x hx hy
  simp only [Function.comp_apply, id_eq, hx, hy, hp.frame_trace]

theorem HessianBound.limit (h : G.HessianBound μ q.toReal C) (hp : G.Positive)
    (hq : q ≠ ∞) (hc : 0 ≤ C) {η : Lp ℝ q μ} {z : ℕ → a.Test4}
    (lim : Tendsto (hp.traceLp μ q ∘ z) atTop (𝓝 η)) :
    ∃ D : Lp V q μ, ‖D‖ ≤ C * ‖η‖ ∧ (∀ᵐ x ∂μ, ⟪hp.frame G x, D x⟫ = η x) ∧
      ∀ w : ℕ → a.Test4, Tendsto (hp.traceLp μ q ∘ w) atTop (𝓝 η) →
        Tendsto (hp.hessianLp μ q ∘ w) atTop (𝓝 D) := by
  obtain ⟨D,bound,all⟩ := limit_of_linear_bound hc (h.lp hp hq hc) lim
  exact ⟨D,bound,hp.trace_of_limit lim (all z lim),all⟩

end Finite

variable [IsProbabilityMeasure μ] (idn : G.TraceIdentities μ)

theorem TraceIdentities.frame_isometry (z : a.Test4) :
    ‖hp.hessianLp μ 2 z‖ = ‖idn.operator hp z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [idn.operator_norm_sq hp, ← (idn z).2]
  have h := hp.hessianLp_moment (μ := μ) (q := 2) (by simp) z
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    Real.sq_sqrt (hp.pair_nonneg (testHess z) _)] using h

/-- The Hessian of a mean-zero Poisson inverse is an isometry onto
its image. This construction uses no bound on the potentials. -/
def DenseTrace.hessian (hd : G.DenseTrace μ) (idn : G.TraceIdentities μ) (hp : G.Positive) :
    (centeredL2 μ) →ₗᵢ[ℝ] Lp V 2 μ :=
  (hp.hessianLp μ 2).extendOfIsometry (idn.dense hp hd) (idn.frame_isometry hp)

theorem DenseTrace.hessian_test (hd : G.DenseTrace μ) (z : a.Test4) :
    hd.hessian idn hp (idn.operator hp z) = hp.hessianLp μ 2 z :=
  LinearMap.extendOfIsometry_eq _ _ _ _

end ComplexCover.Form
end Kahler
