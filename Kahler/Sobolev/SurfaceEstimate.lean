module

public import Kahler.Sobolev.SurfaceW22
public import Kahler.Sobolev.SurfaceApproximation
import Kahler.IntegralMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The real W²,² estimate for all chartwise C² tests

Fatou's lemma passes the full Hessian estimate to the limit. The
zeroth-order and Laplacian terms converge uniformly. No Schauder
estimate or compactness theorem for the Hessians is used.
-/
@[expose] public section
namespace Kahler
open Filter Set MeasureTheory ComplexCoordinates
open scoped Topology

/-- A real Fatou estimate with varying upper bounds converging to a finite
limit. The conclusion includes integrability of the limiting function. -/
theorem integral_le_of_tendsto_ae_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {B : ℕ → ℝ} {c : ℝ}
    (hn : ∀ n, 0 ≤ᵐ[μ] F n) (hi : ∀ n, Integrable (F n) μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (upper : ∀ n, (∫ x, F n x ∂μ) ≤ B n) (cost : Tendsto B atTop (𝓝 c)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c := by
  have mem : ∀ᶠ n in atTop, (∫ x, F n x ∂μ) ∈ Icc 0 (c + 1) := by
    filter_upwards [cost.eventually (gt_mem_nhds (by linarith : c < c + 1))] with n h
    exact ⟨integral_nonneg_of_ae (hn n),(upper n).trans h.le⟩
  obtain ⟨t,_,s,mono,conv⟩ := isCompact_Icc.tendsto_subseq' mem.frequently
  obtain ⟨int,cap⟩ := integral_le_of_tendsto_ae (fun n => hn (s n)) (fun n => hi (s n))
    (lim.mono fun _ hx => hx.comp mono.tendsto_atTop) conv
  exact ⟨int,cap.trans (le_of_tendsto_of_tendsto' conv (cost.comp mono.tendsto_atTop)
    fun n => upper (s n))⟩

private theorem integral_sq_limit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : ℕ → X → ℝ} {f : X → ℝ} {ε : ℕ → ℝ} (zero : Tendsto ε atTop (𝓝 0))
    (cf : Continuous f) (cg : ∀ n, Continuous (F n)) (near : ∀ n x, |F n x - f x| ≤ ε n) :
    Tendsto (fun n => ∫ x, (F n x)^2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (|f x| + 1)^2)
    (Eventually.of_forall fun n => ((cg n).pow 2).aestronglyMeasurable) ?_
    (((cf.abs.add continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  · filter_upwards [zero.eventually (gt_mem_nhds one_pos)] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    calc
      _ = |f x + (F n x - f x)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans
        ((add_le_add le_rfl ((near n x).trans hn.le)).trans (le_abs_self _))
  · refine Eventually.of_forall fun x => Tendsto.pow ?_ 2
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n =>
      (Real.dist_eq _ _).trans_le (near n x)) zero

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {v : M → ℝ}

theorem normalHessianSq_tendsto {u : ℕ → M → ℝ} {x : M}
    (lim : Tendsto (fun n => b.normalSecond (u n) x) atTop (𝓝 (b.normalSecond v x))) :
    Tendsto (fun n => b.normalHessianSq (u n) x) atTop (𝓝 (b.normalHessianSq v x)) := by
  have entry (p q : ι → ℂ) :
      Tendsto (fun n => b.normalSecond (u n) x p q) atTop (𝓝 (b.normalSecond v x p q)) := by
    have h : Continuous (fun T : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ => T p q) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact (h.tendsto _).comp lim
  unfold normalHessianSq
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
  exact (((((entry (X k) (X i)).pow 2).add ((entry (X k) (Y i)).pow 2)).add
    ((entry (Y k) (X i)).pow 2)).add ((entry (Y k) (Y i)).pow 2)).div_const 4

variable [Fintype κ] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

theorem integral_normalHessianSq_le {A : ℝ} (ha : 0 ≤ A)
    (ric : ∀ x, Real.sqrt ((Form.ricci b).contraction (Form.ricci b) b x) ≤ A)
    (hv : a.Twice v) :
    Integrable (b.normalHessianSq v) (b.probability ν) ∧
    (∫ x, b.normalHessianSq v x ∂b.probability ν) ≤
      4 * (∫ x, (b.laplacian v x)^2 ∂b.probability ν) +
        A * ((∫ x, v x ^ 2 ∂b.probability ν) + ∫ x, (b.laplacian v x)^2 ∂b.probability ν) := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have zero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,near,lim⟩ := b.approximate_normalSecond hv (fun n => by unfold ε; positivity) zero
  let U (n : ℕ) := (u n).val
  have val := integral_sq_limit (F := U) (b.probability ν) zero (a.continuous_test hv)
    (fun n => a.continuous_test (Test4.twice (u n))) fun n x => (near n x).1
  have lap := integral_sq_limit (F := fun n => b.laplacian (U n)) (b.probability ν) zero
    (b.continuous_laplacian hv) (fun n => b.continuous_laplacian (Test4.twice (u n)))
    fun n x => (near n x).2
  refine integral_le_of_tendsto_ae_majorant (F := fun n => b.normalHessianSq (U n))
    (fun n => Eventually.of_forall (b.normalHessianSq_nonneg _)) ?_
    (Eventually.of_forall fun x => b.normalHessianSq_tendsto (lim x)) ?_
    ((lap.const_mul 4).add ((val.add lap).const_mul A))
  · intro n
    have c : Continuous (b.normalHessianSq (U n)) := by
      simp_rw [show b.normalHessianSq (U n) = _ from funext (b.normalHessianSq_eq (Test4.twice (u n)))]
      exact ((b.continuous_pureHessian (u n)).add (b.continuous_hessianPair (u n) (u n))).const_mul 2
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro n
    have d := b.twice_dirichlet_le w ν (Test4.twice (u n))
    have l := (abs_le.mp (b.laplacian_lichnerowicz_bound w ν (u n) ric)).1
    dsimp only [U]
    rw [b.integral_normalHessianSq w ν (u n)]
    linarith only [l,mul_le_mul_of_nonneg_left d ha]

theorem sobolevW22_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ v, a.Twice v →
      b.sobolevW22 ν v ≤ E * (Real.sqrt (∫ x, v x ^ 2 ∂b.probability ν) +
        Real.sqrt (∫ x, (b.laplacian v x)^2 ∂b.probability ν)) := by
  obtain ⟨A,ha,ric⟩ := b.ricci_size_bound
  refine ⟨Real.sqrt (5 + A),by positivity,fun v hv => b.sobolevW22_le_of_sq ν (by positivity) ?_⟩
  rw [b.sobolevW22_sq]
  have z : 0 ≤ ∫ x, v x ^ 2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  linarith only [z,b.twice_dirichlet_le w ν hv,(b.integral_normalHessianSq_le w ν ha ric hv).2]

end ComplexCover.Potential
end Kahler
