module

public import LCMA.UniformBounds

/-! # Weak LCMA estimates with no prescribed choice of elliptic solver

The public conclusions use the transposed equation and the intrinsic
source error. Representatives of Sobolev functions are specified a.e.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Topology
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

theorem error_iff {α η D C : ℝ} (ha : 0 < α) (lt : α < 1) (he : 0 < η) (hc : 0 < C)
    (smooth : PoissonHolder ν g α D) (upper : ModulusApproximation w ν p η C)
    (u : H) (zero : (∫ x, u x ∂b.probability ν) = 0) :
    let err := errorProfile w ν p u
    (eLpNorm ⇑u ∞ (b.probability ν) < ∞ ↔ err 1 < ∞) ∧
    ((∃ v : C(X, ℝ), J v = u) ↔ Tendsto err (𝓝[>] 0) (𝓝 0)) ∧
    ((∃ v : C(X, ℝ), J v = u ∧ ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
      ∃ σ A : ℝ, 0 < σ ∧ 0 ≤ A ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, err t ≤ ENNReal.ofReal (A * t ^ σ)) := by
  refine ⟨?_, continuous_iff_error w ν p ha smooth he hc.le upper zero,
    holder_iff_error_power w ν p ha lt.le smooth he hc.le upper zero⟩
  rw [errorProfile_eq w ν p zero_lt_one]
  exact (essentialError_lt_top_iff w ν p ha smooth zero).symm

/-- The three qualitative criteria for a normalized weak solution. -/
def SourceCriterion (g : b.SameClass) (u f : X → ℝ) : Prop :=
    let err := sourceError w ν g f
    (eLpNorm u ∞ (b.probability ν) < ∞ ↔ err 1 < ∞) ∧
    ((∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u) ↔
      Tendsto err (𝓝[>] 0) (𝓝 0)) ∧
    ((∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧
      ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
      ∃ σ A : ℝ, 0 < σ ∧ 0 ≤ A ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, err t ≤ ENNReal.ofReal (A * t ^ σ))

theorem ChartSolution.criterion {α η D C : ℝ} {u f : X → ℝ} (h : ChartSolution ν g u f)
    (ha : 0 < α) (lt : α < 1) (he : 0 < η) (hc : 0 < C)
    (smooth : PoissonHolder ν g α D) (upper : ModulusApproximation w ν p η C) :
    SourceCriterion w ν g u f := by
  have eq := error_iff w ν p ha lt he hc smooth upper (h.data ν) (h.data_centered ν)
  unfold SourceCriterion
  simp_rw [h.sourceError_eq w ν p, ← h.representative ν, ← eLpNorm_congr_ae (h.data_ae ν)]
  exact eq

/-- Both parts of the Hölder norm, with an a.e. identification of
the representative. The factor two bounds the seminorm separately. -/
def HolderRepresentative (b : a.Potential) (u : X → ℝ) (γ A : ℝ) : Prop :=
  ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ (∀ x, |v x| ≤ A) ∧ HolderBound γ (2 * A) v

/-- Source formulation of (1.4a) and (1.5a)–(1.5d). The two-sided
estimates hold in extended norms, also for an unbounded solution. -/
structure SolutionEstimates (s : ModulusConstants) {u f : X → ℝ}
    (h : ChartSolution ν g u f) : Prop where
  criterion : SourceCriterion w ν g u f
  bounded : sourceError w ν g f 1 ≤ 2 * eLpNorm u ∞ (b.probability ν) ∧
    eLpNorm u ∞ (b.probability ν) ≤ ENNReal.ofReal (1 + s.D) * sourceError w ν g f 1
  approximation : ∀ t A : ℝ, 0 < t → t ≤ 1 → 0 ≤ A →
    sourceError w ν g f t ≤ ENNReal.ofReal A →
    ∃ v : C(X, ℝ), WeakApprox ν g t (h.data ν) (J v) ∧
      (∀ x, |v x| ≤ s.D * (t⁻¹ * A)) ∧ HolderBound s.α (s.D * (t⁻¹ * A)) v
  modulus : ∀ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ENNReal.ofReal (continuousModulus v (t ^ s.α⁻¹)) ≤
      ENNReal.ofReal (2 + s.D) * sourceError w ν g f t ∧
    sourceError w ν g f t ≤ ENNReal.ofReal (s.C * continuousModulus v (t ^ (s.η / 2)))
  power : ∀ σ A : ℝ, 0 < σ → 0 ≤ A →
    (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (A * t ^ σ)) →
      HolderRepresentative ν b u (s.α * σ) ((1 + s.D) * A)

/-- The approximation of continuous data is independent of centering.
All transposition solutions are compared by L² uniqueness. -/
structure WeakEstimates (g : b.SameClass) (s : ModulusConstants) : Prop where
  unique : ∀ t : ℝ, 0 < t → ∀ u : H, ∃! v : H, WeakApprox ν g t u v
  continuous : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : C(X, ℝ),
    ∃ v : C(X, ℝ), WeakApprox ν g t (J y) (J v) ∧
      ∀ x, |v x - y x| ≤ s.C * continuousModulus y (t ^ (s.η / 2))
  solution : ∀ {u f : X → ℝ} (h : ChartSolution ν g u f), SolutionEstimates w ν s h

variable {w ν} {u f : X → ℝ} {s : ModulusConstants} {h : ChartSolution ν g u f}
  (e : SolutionEstimates w ν s h) {A : ℝ} in
include e in
/-- Use (1.5a) at unit scale and transfer the bound to any continuous
representative. No control of the source on smaller scales is needed. -/
theorem SolutionEstimates.norm_le_at_one {v : C(X, ℝ)} (hv : ⇑v =ᵐ[b.probability ν] u) (hA : 0 ≤ A)
    (cap : sourceError w ν g f 1 ≤ ENNReal.ofReal A) : ‖v‖ ≤ (1 + s.D) * A := by
  have nn := add_nonneg zero_le_one s.smoothing_nn
  have bd := e.bounded.2.trans (mul_le_mul_of_nonneg_left cap zero_le)
  rw [← eLpNorm_congr_ae hv, ← ENNReal.ofReal_mul nn] at bd
  have ae : ∀ᵐ x ∂b.probability ν, |v x - (0 : C(X, ℝ)) x| ≤ (1 + s.D) * A := by
    filter_upwards [ae_le_eLpNormEssSup (μ := b.probability ν) (f := ⇑v)] with x hx
    have le := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans bd)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (mul_nonneg nn hA)] at le
    simpa using le
  apply (v.norm_le (mul_nonneg nn hA)).mpr
  simpa only [Real.norm_eq_abs, zero_apply, sub_zero] using abs_sub_le_of_ae ae

/-- Any vanishing error majorant gives a continuous representative
and the lower-scale modulus estimate. This also applies to truncations
where the auxiliary potential itself varies with the scale. -/
theorem SolutionEstimates.continuous_of_bound {u f : X → ℝ} {s : ModulusConstants}
    {h : ChartSolution ν g u f} (e : SolutionEstimates w ν s h)
    {M : ℝ → ℝ} (lim : Tendsto M (𝓝[>] 0) (𝓝 0))
    (nn : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ M t)
    (cap : ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (M t)) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      continuousModulus v d ≤ (2 + s.D) * M (d ^ s.α) := by
  have lm := (ENNReal.continuous_ofReal.tendsto _).comp lim
  rw [ENNReal.ofReal_zero] at lm
  have zero : Tendsto (sourceError w ν g f) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lm
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with t ht small
    exact cap t ht small.le
  obtain ⟨v,hv⟩ := e.criterion.2.1.mpr zero
  refine ⟨v,hv,fun d hd hd₁ => ?_⟩
  have ht := Real.rpow_pos_of_pos hd s.α
  have ht₁ := Real.rpow_le_one hd.le hd₁ s.pos.le
  have bd := (e.modulus v hv _ ht ht₁).1.trans
    (mul_le_mul_of_nonneg_left (cap _ ht ht₁) zero_le)
  have hp := add_nonneg zero_le_two s.smoothing_nn
  rw [Real.rpow_rpow_inv hd.le s.pos.ne', ← ENNReal.ofReal_mul hp] at bd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp (nn _ ht ht₁))).mp bd

namespace SliceBounds
variable {w ν p} {s : ModulusConstants} (q : SliceBounds w ν p s)

include q

theorem solution {u f : X → ℝ} (h : ChartSolution ν g u f) : SolutionEstimates w ν s h := by
  have mean := h.data_centered ν
  have id (t : ℝ) (ht : 0 < t) :
      sourceError w ν g f t = essentialError w ν p ht (h.data ν) := by
    rw [h.sourceError_eq w ν p, errorProfile_eq w ν p ht]
  refine ⟨h.criterion w ν p s.pos s.lt s.eta_pos s.approximation_pos q.smooth q.upper, ?_, ?_, ?_, ?_⟩
  · rw [id 1 one_pos, ← eLpNorm_congr_ae (h.data_ae ν)]
    exact ⟨essentialError_le_two_mul w ν p one_pos _,
      eLpNorm_top_le_essentialError w ν p s.pos q.smooth mean⟩
  · intro t A ht _ hn cap
    rw [id t ht] at cap
    obtain ⟨v,eq,sup,semi⟩ := l2Resolvent_smoothing w ν p ht s.pos q.smooth mean hn cap
    exact ⟨v,(weakApprox_iff_eq w ν p ht).mpr eq,sup,semi⟩
  · intro v hu t ht ht₁
    rw [id t ht, ← (h.representative ν v).mpr hu]
    exact ⟨modulus_le_error w ν p ht s.pos q.smooth v ((integral_congr_ae hu).trans h.centered),
      q.upper.error ht s.approximation_pos.le ht₁ v⟩
  · intro σ A hs hn cap
    rw [add_mul,one_mul]
    exact h.holder_of_power w ν p s.pos q.smooth hn hs cap

theorem weakEstimates : WeakEstimates w ν g s := by
  refine ⟨?_,?_,fun h => q.solution h⟩
  · intro t ht u
    exact ⟨_,l2Resolvent_weak w ν p ht u,fun _ eq => (weakApprox_iff_eq w ν p ht).mp eq⟩
  · intro t ht ht₁ y
    exact ⟨_,(weakApprox_iff_eq w ν p ht).mpr (continuousResolvent_toLp w ν p ht y).symm,
      q.upper t ht ht₁ y⟩

end SliceBounds

end LCMA
