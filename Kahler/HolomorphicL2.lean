module

public import Kahler.HolomorphicMinimum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Local strong L² compactness by holomorphic approximation

A uniformly L² bounded sequence with vanishing mean square distance
to holomorphic functions has a holomorphic limit on a subsequence.
The convergence holds simultaneously on all compact subsets.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology Set

section Integral
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {f g h : α → E}

/-- An L² bound from a pointwise triangle inequality. -/
theorem integral_sq_le_of_triangle (mf : AEStronglyMeasurable (fun x => ‖f x‖^2) μ)
    (ig : Integrable (fun x => ‖g x‖^2) μ) (ih : Integrable (fun x => ‖h x‖^2) μ)
    (tri : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) :
    Integrable (fun x => ‖f x‖^2) μ ∧
      (∫ x, ‖f x‖^2 ∂μ) ≤ 2 * ((∫ x, ‖g x‖^2 ∂μ) + ∫ x, ‖h x‖^2 ∂μ) := by
  have bd : (fun x => ‖f x‖^2) ≤ᵐ[μ] (fun x => 2 * (‖g x‖^2 + ‖h x‖^2)) := by
    filter_upwards [tri] with x hx
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, sq_nonneg (‖g x‖ - ‖h x‖)]
  have ok : Integrable (fun x => ‖f x‖^2) μ :=
    Integrable.mono' ((ig.add ih).const_mul 2) mf
      (bd.mono fun _ hx => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx)
  refine ⟨ok,(integral_mono_ae ok ((ig.add ih).const_mul 2) bd).trans_eq ?_⟩
  simp only [integral_const_mul, Pi.add_apply, integral_add ig ih]

variable [TopologicalSpace α] [BorelSpace α] [T2Space α] [IsLocallyFiniteMeasure μ]
  {U K : Set α} {u : ℕ → α → E}

/-- Locally uniform convergence controls the integral on every compact
subset, even when the functions are unbounded near the boundary. -/
theorem integral_sq_of_locally_uniform (lim : TendstoLocallyUniformlyOn u f atTop U)
    (cu : ∀ n, ContinuousOn (u n) U) (cf : ContinuousOn f U)
    (hk : IsCompact K) (sub : K ⊆ U) :
    Tendsto (fun n => ∫ x in K, ‖u n x - f x‖^2 ∂μ) atTop (𝓝 0) := by
  have unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp (lim.mono sub)
  have meas (n) : AEStronglyMeasurable (fun x => ‖u n x - f x‖^2) (μ.restrict K) :=
    ((((cu n).sub cf).norm.pow 2).mono sub).aestronglyMeasurable hk.measurableSet
  rw [show (0 : ℝ) = ∫ _ in K, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall meas) ?_ (continuousOn_const.integrableOn_compact hk) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have a := hn x hx
    rw [dist_comm, dist_eq_norm] at a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) a.le
  · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    simpa using ((lim.tendsto_at (sub hx)).sub (tendsto_const_nhds (x := f x))).norm.pow 2

end Integral


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {U : Set E} {F u : ℕ → E → ℂ} {B : ℝ}

/-- A single subsequence works simultaneously on all compact subsets.
No boundary estimates on either the approximants or the limit are required. -/
theorem holomorphic_subseq_of_approximation (op : IsOpen U)
    (cont : ∀ n, ContinuousOn (F n) U)
    (int : ∀ n, IntegrableOn (fun x => ‖F n x‖^2) U ν)
    (cap : ∀ n, (∫ x in U, ‖F n x‖^2 ∂ν) ≤ B)
    (hol : ∀ n x, x ∈ U → ContDiffAt ℂ 2 (u n) x)
    (err : ∀ n, IntegrableOn (fun x => ‖F n x - u n x‖^2) U ν)
    (lim : Tendsto (fun n => ∫ x in U, ‖F n x - u n x‖^2 ∂ν) atTop (𝓝 0)) :
    ∃ g : E → ℂ, (∀ x ∈ U, ContDiffAt ℂ 2 g x) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K ⊆ U, IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖F (φ n) x - g x‖^2 ∂ν) atTop (𝓝 0) := by
  let := FiniteDimensional.proper ℝ E
  have cu (n) : ContinuousOn (u n) U := fun x hx => (hol n x hx).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := lim.bddAbove_range
  obtain ⟨g,φ,mono,conv⟩ := holomorphic_subseq_of_mass ν op zero_lt_two hol (by
    intro x hx
    refine ⟨U,op.mem_nhds hx,Subset.rfl,op.measurableSet,fun _ => 1,1,2 * (B+C),
      one_pos,fun _ _ => le_rfl,fun n => ?_⟩
    simp only [Real.rpow_two, mul_one]
    have tri := integral_sq_le_of_triangle (f := u n) (g := F n) (h := fun y => F n y - u n y)
      (((cu n).norm.pow 2).aestronglyMeasurable op.measurableSet) (int n) (err n)
      (Eventually.of_forall fun y => by simpa using norm_sub_le (F n y) (F n y - u n y))
    exact ⟨tri.1,tri.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add (cap n) (hC (mem_range_self n))) zero_le_two)⟩)
  have dg := holomorphic_limit op (fun n => hol (φ n)) conv
  have cg : ContinuousOn g U := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  refine ⟨g,dg,φ,mono,?_⟩
  intro K sub hk
  have right := integral_sq_of_locally_uniform (μ := ν) conv (fun n => cu (φ n)) cg hk sub
  have both := ((lim.comp mono.tendsto_atTop).add right).const_mul 2
  rw [add_zero, mul_zero] at both
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) both
  have tri := integral_sq_le_of_triangle (μ := ν.restrict K) (f := fun x => F (φ n) x - g x)
    (g := fun x => F (φ n) x - u (φ n) x) (h := fun x => u (φ n) x - g x)
    (((((cont (φ n)).sub cg).norm.pow 2).mono sub).aestronglyMeasurable hk.measurableSet)
    ((err (φ n)).mono_set sub) (((((cu (φ n)).sub cg).norm.pow 2).mono sub).integrableOn_compact hk)
    (Eventually.of_forall fun x => by
      simpa using norm_add_le (F (φ n) x - u (φ n) x) (u (φ n) x - g x))
  have cost := setIntegral_mono_set (err (φ n)) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall sub)
  exact tri.2.trans (mul_le_mul_of_nonneg_left (add_le_add cost le_rfl) zero_le_two)

end Kahler
