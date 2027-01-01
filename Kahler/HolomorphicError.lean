module

public import Kahler.HolomorphicMinimum
import Mathlib.Tactic.Linarith

/-! # Passing weighted holomorphic approximation to a singular limit

The lower bound on the weights is local and uniform in the sequence.
No upper bound, monotonicity or integrability of the weights is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology Metric Set

/-- An upper bound for nonnegative integrals survives almost everywhere
convergence. Taking a subsequence of the costs avoids any convergence
assumption on the original sequence of costs. -/
theorem integral_le_of_tendsto_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hn : ∀ n, 0 ≤ᵐ[μ] F n) (hi : ∀ n, Integrable (F n) μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (upper : ∀ n, (∫ x, F n x ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have mem (n) : (∫ x, F n x ∂μ) ∈ Icc 0 C := ⟨integral_nonneg_of_ae (hn n), upper n⟩
  obtain ⟨c,hc,φ,mono,cost⟩ := isCompact_Icc.tendsto_subseq mem
  obtain ⟨int,cap⟩ := integral_le_of_tendsto_ae (fun n => hn (φ n)) (fun n => hi (φ n))
    (lim.mono fun _ hx => hx.comp mono.tendsto_atTop) cost
  exact ⟨int,cap.trans hc.2⟩

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {F : E → ℂ} {w : E → ℝ} {ρ : ℕ → E → ℝ} {C : ℝ}

/-- On a compact set where the error weight is at least c, a bound
for the weighted error controls the mass with constant weight c. -/
private theorem local_mass_of_error {ν : Measure E} [IsLocallyFiniteMeasure ν]
    {K : Set E} {c : ℝ} {g : E → ℂ} {r : E → ℝ}
    (hK : IsCompact K) (sub : K ⊆ U) (hc : 0 < c) (lower : ∀ y ∈ K, c ≤ r y)
    (hF : ContinuousOn F U) (hg : ContinuousOn g U)
    (nn : 0 ≤ᵐ[ν.restrict U] (fun y => ‖F y - g y‖^2 * r y))
    (int : IntegrableOn (fun y => ‖F y - g y‖^2 * r y) U ν)
    (cap : (∫ y in U, ‖F y - g y‖^2 * r y ∂ν) ≤ C) :
    IntegrableOn (fun y => ‖g y‖^2 * c) K ν ∧
      (∫ y in K, ‖g y‖^2 * c ∂ν) ≤ 2 * ((∫ y in K, ‖F y‖^2 * c ∂ν) + C) := by
  have ig : IntegrableOn (fun y => ‖g y‖^2 * c) K ν :=
    (((hg.mono sub).norm.pow 2).mul continuousOn_const).integrableOn_compact hK
  have iF : IntegrableOn (fun y => ‖F y‖^2 * c) K ν :=
    (((hF.mono sub).norm.pow 2).mul continuousOn_const).integrableOn_compact hK
  have step (y : E) (hy : y ∈ K) : ‖g y‖^2 * c ≤
      2 * (‖F y‖^2 * c + ‖F y - g y‖^2 * r y) := by
    have tri : ‖g y‖ ≤ ‖F y‖ + ‖F y - g y‖ := by
      simpa using norm_sub_le (F y) (F y - g y)
    have sq : ‖g y‖^2 ≤ 2 * (‖F y‖^2 + ‖F y - g y‖^2) := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2, sq_nonneg (‖F y‖ - ‖F y - g y‖)]
    linarith only [mul_le_mul_of_nonneg_right sq hc.le,
      mul_le_mul_of_nonneg_left (lower y hy) (sq_nonneg ‖F y - g y‖)]
  have bound := setIntegral_mono_on ig ((iF.add (int.mono_set sub)).const_mul 2)
    hK.measurableSet step
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul, integral_add iF (int.mono_set sub)] at bound
  have cost := (setIntegral_mono_set int nn (Eventually.of_forall sub)).trans cap
  exact ⟨ig, by linarith only [bound,cost]⟩

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- If the target admits holomorphic approximations with uniformly
bounded weighted L² error, the same bound holds at the limiting weight.
The target need only be continuous in the open domain. -/
theorem holomorphic_error_limit (ν : Measure E) [ν.IsAddHaarMeasure]
    (op : IsOpen U) (hF : ContinuousOn F U)
    (nn : ∀ n x, x ∈ U → 0 ≤ ρ n x)
    (lim : ∀ᵐ x ∂ν.restrict U, Tendsto (fun n => ρ n x) atTop (𝓝 (w x)))
    (lower : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ n y, y ∈ V → c ≤ ρ n y)
    (approx : ∀ n, ∃ g : E → ℂ, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧
      IntegrableOn (fun y => ‖F y - g y‖^2 * ρ n y) U ν ∧
      (∫ y in U, ‖F y - g y‖^2 * ρ n y ∂ν) ≤ C) :
    ∃ g : E → ℂ, (∀ y ∈ U, ContDiffAt ℂ 2 g y) ∧
      IntegrableOn (fun y => ‖F y - g y‖^2 * w y) U ν ∧
      (∫ y in U, ‖F y - g y‖^2 * w y ∂ν) ≤ C := by
  let := FiniteDimensional.proper ℝ E
  choose u reg int cap using approx
  have pos (n) : 0 ≤ᵐ[ν.restrict U] (fun y => ‖F y - u n y‖^2 * ρ n y) := by
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    exact mul_nonneg (sq_nonneg _) (nn n y hy)
  obtain ⟨g,φ,mono,conv⟩ := holomorphic_subseq_of_mass ν op zero_lt_two reg (by
    intro x hx
    obtain ⟨V,hV,c,hc,base⟩ := lower x hx
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (op.mem_nhds hx) hV)
    have K := isCompact_closedBall x r
    refine ⟨closedBall x r, closedBall_mem_nhds x hr, sub.trans inter_subset_left,
      K.measurableSet, fun _ => c, c, 2 * ((∫ y in closedBall x r, ‖F y‖^2 * c ∂ν) + C),
      hc, fun _ _ => le_rfl, fun n => ?_⟩
    simp only [Real.rpow_two]
    exact local_mass_of_error K (sub.trans inter_subset_left) hc
      (fun y hy => base n y (sub hy).2) hF
      (fun y hy => (reg n y hy).continuousAt.continuousWithinAt) (pos n) (int n) (cap n))
  refine ⟨g,holomorphic_limit op (fun n => reg (φ n)) conv,?_⟩
  refine integral_le_of_tendsto_ae_bound (fun n => pos (φ n))
    (fun n => int (φ n)) ?_ (fun n => cap (φ n))
  filter_upwards [ae_restrict_mem op.measurableSet, lim] with y hy hw
  exact ((tendsto_const_nhds.sub (conv.tendsto_at hy)).norm.pow 2).mul
    (hw.comp mono.tendsto_atTop)

end Kahler
