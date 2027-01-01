module

public import LCMA.BoundedPower
public import Kahler.PowerNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Power domination, continuous representatives and truncation

Tian–Zheng, Corollary 1.8(i) and Claim 5.12. The continuous branch
uses a single representative throughout. In the truncation argument
both the residual and the bounded auxiliary potential can change at
every scale. Neither continuity in space of those potentials nor
measurability in the scale parameter is required.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Pointwise oscillation, used only with bounds on both sides. -/
def scalarOscillation {X : Type*} (ψ : X → ℝ) : ℝ := (⨆ x, ψ x) - ⨅ x, ψ x

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s : ModulusConstants} {Λ A K B : ℝ} {u f r : X → ℝ} {m : Measure X}

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν
local notation "J" => ContinuousMap.toLp 2 μ ℝ

section ContinuousPower
variable {ψ : C(X,ℝ)}

/-- Equations (1.8a–c) and the Hölder conclusion on the same continuous
representative. Only B is multiplied by the conversion factor in (5.17). -/
def PowerRegularity (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (g : b.SameClass) (u f : X → ℝ) (ψ : C(X,ℝ)) (s : ModulusConstants)
    (Λ A K B : ℝ) : Prop :=
  let D := Λ ^ (n : ℝ)⁻¹ / n * B
  (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
    ENNReal.ofReal (s.mixed Λ A K D ψ t)) ∧
  ∃ v : C(X,ℝ), ⇑v =ᵐ[b.probability ν] u ∧
    ‖v‖ ≤ (1 + s.D) * (Λ * A + (K+D) * s.T + D * scalarOscillation ψ) ∧
    (∀ d : ℝ, 0 < d → d ≤ 1 → continuousModulus v d ≤ (2 + s.D) *
      (Λ * A * d ^ s.α + (K+D) * (s.T * d ^ (s.α * s.η)) +
        D * (s.C * continuousModulus ψ (d ^ (s.α * s.η / 2))))) ∧
    ∀ γ M : ℝ, 0 < γ → γ ≤ 1 → 0 ≤ M → HolderBound γ M ψ →
      HolderBound (s.α * s.η * γ / 2)
        (2 * ((1 + s.D) * (Λ*A + (K+D)*s.T + D*(s.C*M)))) v

theorem MixedEstimates.powerRegularity (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g u f)
    (src : MixedSource ν g f (J ψ) A K (Λ ^ (n : ℝ)⁻¹ / n * B)) :
    PowerRegularity w ν g u f ψ s Λ A K B := by
  obtain ⟨v,hv,mod⟩ := e.modulus sol src
  refine ⟨e.error sol src,v,hv,?_,mod,?_⟩
  · have compact := isCompact_range ψ.continuous
    have ran : ∀ᵐ x ∂μ, (⨅ y, ψ y) ≤ J ψ x ∧ J ψ x ≤ ⨆ y, ψ y := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ψ] with x hx
      rw [hx]
      exact ⟨ciInf_le compact.bddBelow x, le_ciSup compact.bddAbove x⟩
    have cap := e.oscillation sol src ran 1 one_pos le_rfl
    rw [mul_one, Real.one_rpow, mul_one] at cap
    obtain ⟨x⟩ := ‹Nonempty X›
    have osc : 0 ≤ scalarOscillation ψ :=
      sub_nonneg.mpr ((ciInf_le compact.bddBelow x).trans (le_ciSup compact.bddAbove x))
    exact (e.solution sol).norm_le_at_one hv (add_nonneg
      (add_nonneg (mul_nonneg e.density_pos.le src.constant_nn)
        (mul_nonneg (add_nonneg src.trace_nn src.mixed_nn) s.trace_nn))
      (mul_nonneg src.mixed_nn osc)) cap
  · intro γ M pos le nn semi
    obtain ⟨v',hv',_,bound⟩ := e.holder sol src pos le nn semi
    have same : v' = v := ContinuousMap.ext fun x => congrFun
      (Measure.eq_of_ae_eq (hv'.trans hv.symm) v'.continuous v.continuous) x
    exact same ▸ bound

/-- Corollary 1.8(i) using the local Bedford–Taylor definition for
continuous potentials. The mass bound can vanish. -/
theorem MixedEstimates.continuous_power (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g u f) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → Dinew b)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hr : AEMeasurable r μ) (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (power : UnitPower b ψ m)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m) :
    PowerRegularity w ν g u f ψ s Λ A K B :=
  e.powerRegularity sol (MixedSource.of_power w ν hb hn hg rho high ha hk hB hr size power dom)

/-- Same conclusion when (1.9) is expressed using decreasing products.
Identification in L² suffices and requires no separate MA solver. -/
theorem MixedEstimates.continuous_boundedPower (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g u f) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hr : AEMeasurable r μ) (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (power : BoundedUnitPower b ψ m)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m) :
    PowerRegularity w ν g u f ψ s Λ A K B := by
  have eq : power.element ν = J ψ := Lp.ext ((power.element_ae ν).trans
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ψ).symm)
  apply e.powerRegularity sol
  rw [← eq]
  exact MixedSource.of_bounded_power w ν hb hn hg rho high ha hk hB hr size power dom

end ContinuousPower

/-- The coefficient in (5.20) is independent of the scale, the metric,
the auxiliary potential, the residual and both truncation heights. -/
def ModulusConstants.truncationConstant (s : ModulusConstants) (k : ℕ) (Λ : ℝ) :=
  let d := Λ ^ (k : ℝ)⁻¹ / k
  max (max Λ s.T) (max (d*s.T) d)

theorem ModulusConstants.truncationConstant_pos (s : ModulusConstants) (k : ℕ) (hl : 0 < Λ) :
    0 < s.truncationConstant k Λ :=
  hl.trans_le ((le_max_left _ _).trans (le_max_left _ _))

/-- One instance of (1.7) and (1.9), with an arbitrary bounded PSH
potential in the monotone definition of its top power. -/
def BoundedPowerSource (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
    (f ψ : X → ℝ) (A K B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ ∃ (r : X → ℝ) (m : Measure X), AEMeasurable r (b.probability ν) ∧
    (∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|) ∧
    BoundedUnitPower b ψ m ∧
    weightMeasure (b.probability ν) (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m

omit [CompactSpace X] [Nonempty X] in
private theorem bounded_range {ψ : X → ℝ} (p : BoundedUnitPower b ψ m) (x : X) :
    (⨅ y, ψ y) ≤ ψ x ∧ ψ x ≤ (⨅ y, ψ y) + scalarOscillation ψ := by
  obtain ⟨C,bound⟩ := p.raw.bounded
  rw [scalarOscillation,add_sub_cancel]
  exact ⟨ciInf_le ⟨-C,forall_mem_range.mpr fun y => (abs_le.mp (bound y)).1⟩ x,
    le_ciSup ⟨C,forall_mem_range.mpr fun y => (abs_le.mp (bound y)).2⟩ x⟩

omit [CompactSpace X] in
theorem BoundedPowerSource.osc_nonneg {ψ : X → ℝ} (h : BoundedPowerSource ν g f ψ A K B) :
    0 ≤ scalarOscillation ψ := by
  obtain ⟨_,_,_,_,_,_,p,_⟩ := h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (le_add_iff_nonneg_right _).mp ((bounded_range p x).1.trans (bounded_range p x).2)

/-- Claim 5.12 at a single scale, directly from power domination.
The true oscillation works without maxima, minima or continuity. -/
theorem MixedEstimates.power_truncation (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g u f) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (hk : 0 ≤ K) {ψ : X → ℝ} (h : BoundedPowerSource ν g f ψ A K B)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    sourceError w ν g f t ≤ ENNReal.ofReal (s.truncationConstant n Λ *
      (A*t + K*t^s.η + B*(1 + scalarOscillation ψ))) := by
  have osc := h.osc_nonneg
  obtain ⟨ha,hB,r,m,hr,size,power,dom⟩ := h
  have src := MixedSource.of_bounded_power w ν hb hn hg rho high ha hk hB hr size power dom
  have ran : ∀ᵐ x ∂μ, (⨅ y, ψ y) ≤ power.element ν x ∧
      power.element ν x ≤ (⨅ y, ψ y) + scalarOscillation ψ := by
    filter_upwards [power.element_ae ν] with x hx
    rw [hx]
    exact bounded_range power x
  refine (e.truncated sol src ran ht ht₁).trans (ENNReal.ofReal_le_ofReal ?_)
  let C := s.truncationConstant n Λ
  let d := Λ ^ (n : ℝ)⁻¹ / n
  have a₁ := mul_le_mul_of_nonneg_right (show Λ ≤ C from
    (le_max_left _ _).trans (le_max_left _ _)) (mul_nonneg ha ht.le)
  have a₂ := mul_le_mul_of_nonneg_right (show s.T ≤ C from
    (le_max_right _ _).trans (le_max_left _ _)) (mul_nonneg hk (Real.rpow_nonneg ht.le s.η))
  have a₃ := mul_le_mul_of_nonneg_right (show d*s.T ≤ C from
    (le_max_left _ _).trans (le_max_right _ _)) hB
  have a₄ := mul_le_mul_of_nonneg_right (show d ≤ C from
    (le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg hB osc)
  change Λ * (A*t) + K*s.T*t^s.η + d*B*(s.T + scalarOscillation ψ) ≤
    C * (A*t + K*t^s.η + B*(1 + scalarOscillation ψ))
  linarith only [a₁,a₂,a₃,a₄]

/-- Both conclusions of Claim 5.12. The estimate at distance d uses
the truncation at d^α, including its own oscillation. -/
def TruncationEstimate (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (g : b.SameClass) (u f : X → ℝ) (s : ModulusConstants) (Λ K : ℝ)
    (A B : ℝ → ℝ) (ψ : ℝ → X → ℝ) : Prop :=
  let M (t : ℝ) := s.truncationConstant n Λ *
    (A t * t + K * t ^ s.η + B t * (1 + scalarOscillation (ψ t)))
  (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (M t)) ∧
  (Tendsto (fun t => t * A t) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun t => B t * (1 + scalarOscillation (ψ t))) (𝓝[>] 0) (𝓝 0) →
    Tendsto (sourceError w ν g f) (𝓝[>] 0) (𝓝 0) ∧
    ∃ v : C(X,ℝ), ⇑v =ᵐ[b.probability ν] u ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      ENNReal.ofReal (continuousModulus v d) ≤
        ENNReal.ofReal (2 + s.D) * sourceError w ν g f (d ^ s.α) ∧
      continuousModulus v d ≤ (2 + s.D) * M (d ^ s.α))

/-- The two independent limits in Claim 5.12 are sufficient.
No uniform bound on the oscillations or truncation heights is used. -/
theorem MixedEstimates.truncation (e : MixedEstimates w ν g s Λ)
    (sol : ChartSolution ν g u f) (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → BoundedDinew b)
    (hk : 0 ≤ K) {A B : ℝ → ℝ} {ψ : ℝ → X → ℝ}
    (atScale : ∀ t : ℝ, 0 < t → t ≤ 1 → BoundedPowerSource ν g f (ψ t) (A t) K (B t)) :
    TruncationEstimate w ν g u f s Λ K A B ψ := by
  unfold TruncationEstimate
  intro M
  have cap (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
      sourceError w ν g f t ≤ ENNReal.ofReal (M t) :=
    e.power_truncation sol hb hn hg rho high hk (atScale t ht ht₁) ht ht₁
  refine ⟨cap,fun small tail => ?_⟩
  have pow : Tendsto (fun t : ℝ => t ^ s.η) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow s.eta_pos.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) s.η (.inr s.eta_pos.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have lim : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    simpa only [M, mul_comm _ (A _), mul_zero, zero_add] using
      (((small.add (pow.const_mul K)).add tail).const_mul (s.truncationConstant n Λ))
  have nn (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : 0 ≤ M t := by
    have src := atScale t ht ht₁
    exact mul_nonneg (s.truncationConstant_pos n e.density_pos).le
      (add_nonneg (add_nonneg (mul_nonneg src.1 ht.le)
        (mul_nonneg hk (Real.rpow_nonneg ht.le _)))
        (mul_nonneg src.2.1 (add_nonneg zero_le_one src.osc_nonneg)))
  obtain ⟨v,hv,mod⟩ := (e.solution sol).continuous_of_bound w ν lim nn cap
  refine ⟨(e.solution sol).criterion.2.1.mp ⟨v,hv⟩,v,hv,fun d hd hd₁ => ⟨?_,mod d hd hd₁⟩⟩
  have h := ((e.solution sol).modulus v hv _ (Real.rpow_pos_of_pos hd s.α)
    (Real.rpow_le_one hd.le hd₁ s.pos.le)).1
  rwa [Real.rpow_rpow_inv hd.le s.pos.ne'] at h

/-- Constants and exponents are selected before the metric, the source
and all scale-dependent decompositions. -/
theorem UniformWeakEstimates.truncation (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (high : n ≠ 1 → BoundedDinew b)
    {lo : ℝ} (hl : 0 < lo) (le : lo ≤ Λ) :
    ∃ s : ModulusConstants, 0 < s.truncationConstant n Λ ∧
      ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, lo ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ (u f : X → ℝ) (K : ℝ) (A B : ℝ → ℝ) (ψ : ℝ → X → ℝ),
      ChartSolution ν g u f → 0 ≤ K →
      (∀ t : ℝ, 0 < t → t ≤ 1 → BoundedPowerSource ν g f (ψ t) (A t) K (B t)) →
      TruncationEstimate w ν g u f s Λ K A B ψ := by
  obtain ⟨s,est⟩ := e lo Λ hl le
  exact ⟨s,s.truncationConstant_pos n (hl.trans_le le),
    fun g hg rho _ _ _ _ _ _ sol hk atScale =>
      (est g hg rho).truncation sol hb hn hg (fun x => (rho x).2) high hk atScale⟩

/-- Corollary 1.8(i) for continuous auxiliary potentials, with uniform
constants chosen before the metric and the data in (1.7) and (1.9). -/
theorem UniformWeakEstimates.continuousPower (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (high : n ≠ 1 → Dinew b)
    {lo : ℝ} (hl : 0 < lo) (le : lo ≤ Λ) :
    ∃ s : ModulusConstants, ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, lo ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ (u f r : X → ℝ) (ψ : C(X,ℝ)) (m : Measure X) (A K B : ℝ),
      ChartSolution ν g u f → 0 ≤ A → 0 ≤ K → 0 ≤ B → AEMeasurable r μ →
      (∀ᵐ x ∂g.val.probability ν, |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|) →
      UnitPower b ψ m →
      weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m →
      PowerRegularity w ν g u f ψ s Λ A K B := by
  obtain ⟨s,est⟩ := e lo Λ hl le
  exact ⟨s,fun g hg rho _ _ _ _ _ _ _ _ sol =>
    (est g hg rho).continuous_power sol hb hn hg (fun x => (rho x).2) high⟩

/-- Remark 5.11 with only a bounded auxiliary solution of the normalized
equation. The oscillation budget is fixed before the density. -/
theorem UniformWeakEstimates.boundedNormalizedSource (e : UniformWeakEstimates b w ν)
    (hb : b.Smooth) (hn : 0 < n) (high : n ≠ 1 → BoundedDinew b)
    {lo O : ℝ} (hl : 0 < lo) (le : lo ≤ Λ) (ho : 0 ≤ O) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, lo ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ (u f r ψ : X → ℝ) (K : ℝ), ChartSolution ν g u f → 0 ≤ K →
      MemLp r n μ → 0 < lpNorm r n μ →
      (∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|) →
      BoundedUnitPower b ψ (weightMeasure μ (normalizedPower μ n r)) → scalarOscillation ψ ≤ O →
      eLpNorm u ∞ μ ≤ ENNReal.ofReal (C * (K + lpNorm r n μ)) := by
  obtain ⟨C,hC,bound⟩ := e.boundedPower hb hn high hl le
  refine ⟨C*(1+O),by positivity,fun g hg rho u f r ψ K sol hk mem pos size power osc => ?_⟩
  have eq := (normalizedPower_spec hn mem pos).2.2.2
  have cap := bound g hg rho u f r ψ _ 0 K _ _ _ sol le_rfl hk pos.le
    mem.aestronglyMeasurable.aemeasurable (by simpa only [zero_add] using size) power eq.le
    (bounded_range power)
  refine cap.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [zero_add,add_sub_cancel_left,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [mul_nonneg hk ho,mul_le_mul_of_nonneg_left osc pos.le]

end LCMA
