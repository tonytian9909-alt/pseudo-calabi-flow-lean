module

public import LCMA.BoundedMeasure
public import LCMA.PowerCorollaries
public import Kahler.SmoothMeasureOrder

/-! # The mixed hypothesis as an inequality of Borel measures

The trace measure has mass n in probability units. Its uniqueness and
the equivalence between distributional and measure domination use only
smooth scalar approximation. Neither Dinew's inequality nor an absolute
continuity assumption on the mixed measure enters the direct estimates.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

variable [DecidableEq ι] [Fintype κ] [Nonempty X]
  {b : a.Potential} {g : b.SameClass} (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {ψ : X → ℝ} {m m' : Measure X} {A K B Λ : ℝ} {r f u : X → ℝ}

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν
local notation "ρ" => g.val.probability ν

include w in
theorem IsMixedMeasure.unique {p : Lp ℝ 2 μ} (test : IsMixedMeasure ν g p m)
    (test' : IsMixedMeasure ν g p m') (hn : 0 < n) : m = m' := by
  let := test.finite w ν hn
  let := test'.finite w ν hn
  exact le_antisymm
    (measure_le_of_integral_smooth a fun ξ sm nn => by rw [test ξ sm nn, test' ξ sm nn])
    (measure_le_of_integral_smooth a fun ξ sm nn => by rw [test ξ sm nn, test' ξ sm nn])

include w in
/-- Every bounded potential with a decreasing product determines
a unique mixed measure, even when it is discontinuous. -/
theorem BoundedUnitPower.exists_unique_mixed (power : BoundedUnitPower b ψ m)
    (hn : 0 < n) (g : b.SameClass) :
    ∃! σ : Measure X, IsMixedMeasure ν g (power.element ν) σ := by
  obtain ⟨σ,_,lim⟩ := power.raw.first_mixed w ν hn g
  obtain ⟨v,φ,seq⟩ := power.raw.approximable
  have mixed := power.mixed w ν g seq (lim v φ seq)
  exact ⟨_,mixed,fun _ h => h.unique w ν mixed hn⟩

include w in
/-- In particular a bounded PSH potential itself suffices when
the positive-slope equation supplies its regularization. -/
theorem BoundedRelativePSH.exists_unique_mixed (h : BoundedRelativePSH b ψ)
    (solve : b.AffineMA) (hb : b.Smooth) (hn : 0 < n) (g : b.SameClass) :
    ∃! σ : Measure X, IsMixedMeasure ν g ((h.unitPower solve hb).element ν) σ :=
  (h.unitPower solve hb).exists_unique_mixed w ν hn g

include w in
/-- The converse to `MixedDominates.of_measure`. This recovers the
inequality on all Borel sets from the distributional comparison. -/
theorem IsMixedMeasure.dominates_iff {p : Lp ℝ 2 μ} (test : IsMixedMeasure ν g p m)
    (hn : 0 < n) (hb : 0 ≤ B) :
    MixedDominates ν g p B r ↔ AEMeasurable r ρ ∧
      weightMeasure ρ (fun x => |r x|) ≤ ENNReal.ofReal B • m := by
  refine ⟨fun h => ⟨h.integrable.aemeasurable,?_⟩,
    fun d => MixedDominates.of_measure w ν hb m hn test d.1 d.2⟩
  let := test.finite w ν hn
  let := m.smul_finite (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (weightMeasure ρ (fun x => |r x|)) := by
    constructor
    rw [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable.abs
        (ae_of_all _ (fun x => abs_nonneg (r x)))]
    exact ENNReal.ofReal_lt_top
  apply measure_le_of_integral_smooth a
  intro ξ sm nn
  have ct : Continuous ξ := a.continuous_test fun i => (sm i).of_le (by simp)
  have int : Integrable ξ (weightMeasure ρ (fun x => |r x|)) :=
    ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (weightMeasure_transfer (fun x => abs_nonneg (r x)) h.integrable.abs
    ct.measurable int).2, integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul,
    test ξ sm nn]
  exact ((mixedDominates_iff_smooth w ν hb).mp h).2 ξ sm nn

/-- At prescribed heights A and K, this is the smallest nonnegative
residual for which the source can satisfy the required decomposition. -/
def sourceExcess (g : b.SameClass) (f : X → ℝ) (A K : ℝ) (x : X) : ℝ :=
  max (|f x| - (A + K * Wedge.trace (b.frame g.val x).w)) 0

omit [MeasurableSpace X] [BorelSpace X] [Fintype κ] [Nonempty X] [CompactSpace X] in
theorem sourceExcess_nonneg (g : b.SameClass) (f : X → ℝ) (A K : ℝ) (x : X) :
    0 ≤ sourceExcess g f A K x := le_max_right _ _

omit [MeasurableSpace X] [BorelSpace X] [Fintype κ] [Nonempty X] [CompactSpace X] in
theorem sourceExcess_le_iff (x : X) {R : ℝ} (hR : 0 ≤ R) :
    sourceExcess g f A K x ≤ R ↔ |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + R := by
  rw [sourceExcess,max_le_iff, and_iff_left hR,sub_le_iff_le_add']

omit [Fintype κ] [Nonempty X] [CompactSpace X] in
theorem sourceExcess_measurable {σ : Measure X} (hf : AEMeasurable f σ) :
    AEMeasurable (sourceExcess g f A K) σ := by
  have ct : Continuous (fun x => A + K * Wedge.trace (b.frame g.val x).w) :=
    continuous_const.add (continuous_const.mul (b.continuous_trace_frame g.val))
  exact (hf.norm.sub ct.aemeasurable).max aemeasurable_const

omit [Fintype κ] [Nonempty X] [CompactSpace X] [BorelSpace X] in
private theorem excess_size {σ : Measure X} :
    ∀ᵐ x ∂σ, |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |sourceExcess g f A K x| :=
  ae_of_all _ fun x => (sourceExcess_le_iff x (abs_nonneg _)).mp (le_abs_self _)

include w in
/-- Eliminate the existential residual from the mixed hypothesis.
The weight is taken in the moving volume and no power is involved. -/
theorem IsMixedMeasure.source_iff {p : Lp ℝ 2 μ} (test : IsMixedMeasure ν g p m)
    (hn : 0 < n) (hf : AEMeasurable f ρ) (ha : 0 ≤ A) (hk : 0 ≤ K) (hb : 0 ≤ B) :
    MixedSource ν g f p A K B ↔
      weightMeasure ρ (sourceExcess g f A K) ≤ ENNReal.ofReal B • m := by
  constructor
  · intro h
    obtain ⟨r,size,dom⟩ := h.decomposition
    apply le_trans _ ((test.dominates_iff w ν hn hb).mp dom).2
    apply withDensity_mono
    exact size.mono fun x hx =>
      ENNReal.ofReal_le_ofReal ((sourceExcess_le_iff x (abs_nonneg _)).mpr hx)
  intro h
  refine ⟨ha,hk,hb,sourceExcess g f A K,excess_size,
    (test.dominates_iff w ν hn hb).mpr ⟨sourceExcess_measurable hf,?_⟩⟩
  simpa only [abs_of_nonneg (sourceExcess_nonneg _ _ _ _ _)] using h

include w in
/-- The same minimal residual tests top-power domination, now in
background volume. This also applies separately at every truncation
scale and when B = 0. -/
theorem BoundedUnitPower.source_iff (power : BoundedUnitPower b ψ m)
    (hf : AEMeasurable f ρ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    BoundedPowerSource ν g f ψ A K B ↔
      weightMeasure μ (fun x => sourceExcess g f A K x ^ n) ≤ ENNReal.ofReal (B^n) • m := by
  obtain ⟨_,rep⟩ := g.property
  have ac : μ ≪ ρ := by
    rw [rep.symm.probability_ratio w ν]
    exact withDensity_absolutelyContinuous _ _
  constructor
  · rintro ⟨_,_,r,m',_,size,p',dom⟩
    rw [power.unique p']
    apply le_trans _ dom
    apply withDensity_mono
    filter_upwards [ac.ae_le size] with x hx
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (sourceExcess_nonneg _ _ _ _ _)
        ((sourceExcess_le_iff x (abs_nonneg _)).mpr hx) _)
  intro h
  refine ⟨ha,hb,sourceExcess g f A K,m,sourceExcess_measurable (hf.mono_ac ac),
    excess_size,power,?_⟩
  simpa only [abs_of_nonneg (sourceExcess_nonneg _ _ _ _ _)] using h

variable {w ν} {s : ModulusConstants}

namespace MixedEstimates

/-- Direct mixed domination by a bounded potential. The exact
oscillation is used also for a noncontinuous representative. No
domination of the top power or solver for it is needed. -/
theorem bounded_mixed (e : MixedEstimates w ν g s Λ) (sol : ChartSolution ν g u f)
    {p : Lp ℝ 2 μ} (test : IsMixedMeasure ν g p m) (hn : 0 < n)
    (rep : ⇑p =ᵐ[μ] ψ) (bd : ∃ C : ℝ, ∀ x, |ψ x| ≤ C)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (dom : weightMeasure ρ (sourceExcess g f A K) ≤ ENNReal.ofReal B • m) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
      ENNReal.ofReal (Λ*A*t + (K+B)*(s.T*t^s.η) + B * scalarOscillation ψ)) ∧
    eLpNorm u ∞ μ ≤ ENNReal.ofReal
      ((1+s.D) * (Λ*A + (K+B)*s.T + B * scalarOscillation ψ)) := by
  have src := (test.source_iff w ν hn sol.integrable.aemeasurable ha hk hb).mpr dom
  obtain ⟨C,cap⟩ := bd
  have ran : ∀ᵐ x ∂μ, (⨅ y, ψ y) ≤ p x ∧ p x ≤ ⨆ y, ψ y := by
    filter_upwards [rep] with x hx
    rw [hx]
    exact ⟨ciInf_le ⟨-C,Set.forall_mem_range.mpr fun y => (abs_le.mp (cap y)).1⟩ x,
      le_ciSup ⟨C,Set.forall_mem_range.mpr fun y => (abs_le.mp (cap y)).2⟩ x⟩
  exact ⟨e.oscillation sol src ran, e.bounded sol src ran⟩

/-- Both caps are valid at each scale. One continuous representative
attains the sup norm bound and all the Hölder bounds simultaneously.
The original mixed coefficient B is unchanged. -/
theorem continuous_mixed (e : MixedEstimates w ν g s Λ) (sol : ChartSolution ν g u f)
    {φ : C(X,ℝ)} (test : IsMixedMeasure ν g (ContinuousMap.toLp 2 μ ℝ φ) m)
    (hn : 0 < n) (ha : 0 ≤ A) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (dom : weightMeasure ρ (sourceExcess g f A K) ≤ ENNReal.ofReal B • m) :
    (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
      min (ENNReal.ofReal (s.mixed Λ A K B φ t))
        (ENNReal.ofReal (Λ*A*t + (K+B)*(s.T*t^s.η) + B * scalarOscillation φ))) ∧
    ∃ v : C(X,ℝ), ⇑v =ᵐ[μ] u ∧
      ‖v‖ ≤ (1+s.D) * (Λ*A + (K+B)*s.T + B * scalarOscillation φ) ∧
      (∀ d : ℝ, 0 < d → d ≤ 1 →
        continuousModulus v d ≤ (2+s.D) * s.mixed Λ A K B φ (d ^ s.α)) ∧
      ∀ γ M : ℝ, 0 < γ → γ ≤ 1 → 0 ≤ M → HolderBound γ M φ →
        HolderBound (s.α*s.η*γ/2) (2*((1+s.D)*(Λ*A + (K+B)*s.T + B*(s.C*M)))) v := by
  have src := (test.source_iff w ν hn sol.integrable.aemeasurable ha hk hb).mpr dom
  have cap := (e.bounded_mixed sol test hn (ContinuousMap.coeFn_toLp μ φ)
    ((HasCompactSupport.of_compactSpace _).exists_bound_of_continuous φ.continuous)
    ha hk hb dom).1
  obtain ⟨v,hv,mod⟩ := e.modulus sol src
  refine ⟨fun t ht le => le_min (e.error sol src t ht le) (cap t ht le),v,hv,?_,?_,?_⟩
  · have unit := cap 1 one_pos le_rfl
    rw [mul_one, Real.one_rpow, mul_one] at unit
    have compact := isCompact_range φ.continuous
    obtain ⟨x⟩ := ‹Nonempty X›
    have nn : 0 ≤ scalarOscillation φ :=
      sub_nonneg.mpr ((ciInf_le compact.bddBelow x).trans (le_ciSup compact.bddAbove x))
    exact (e.solution sol).norm_le_at_one hv (add_nonneg
      (add_nonneg (mul_nonneg e.density_pos.le ha) (mul_nonneg (add_nonneg hk hb) s.trace_nn))
      (mul_nonneg hb nn)) unit
  · intro d hd le
    rw [s.mixed_scale Λ A K B φ hd.le]
    exact mod d hd le
  intro γ M pos le nn semi
  obtain ⟨v',hv',_,bound⟩ := e.holder sol src pos le nn semi
  have same : v' = v := ContinuousMap.ext fun x => congrFun
    (Measure.eq_of_ae_eq (hv'.trans hv.symm) v'.continuous v.continuous) x
  exact same ▸ bound

/-- Truncation with the canonical residual and the canonical top power.
The potential and the source heights can vary independently at each
scale. No extra family of measures or residuals has to be supplied. -/
theorem truncation_of_excess (e : MixedEstimates w ν g s Λ) (sol : ChartSolution ν g u f)
    (solve : b.AffineMA) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (upper : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (hk : 0 ≤ K) {A B : ℝ → ℝ} {φ : ℝ → X → ℝ}
    (data : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A t ∧ 0 ≤ B t ∧
      ∃ h : BoundedRelativePSH b (φ t),
        weightMeasure μ (fun x => sourceExcess g f (A t) K x ^ n) ≤
          ENNReal.ofReal (B t ^ n) • h.topPower solve hb) :
    TruncationEstimate w ν g u f s Λ K A B φ := by
  apply e.truncation sol hb hn hg upper high hk
  intro t ht le
  obtain ⟨ha,hB,h,dom⟩ := data t ht le
  exact ((h.unitPower solve hb).source_iff w ν sol.integrable.aemeasurable ha hB).mpr dom

end MixedEstimates
end LCMA
