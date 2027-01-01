module

public import LCMA.SpectralCutoff
import Kahler.Heat.HeatSpectralSum

/-! # Tian–Zheng (5.35a), spectral form

The loss in volume at scale r / q is at most polynomial in q. Combining
this with Claim 5.20 at each smaller scale controls every finite spectral
sum, hence also the unordered sum over the entire orthonormal family.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover MeasureTheory

variable {X H : Type*} [MetricSpace X] [MeasurableSpace X] [Nonempty X]
  {d : Family H X} {μ : Measure X} [IsFiniteMeasure μ]
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- Round up the growth exponent once, before choosing the metric or
scale ratio. This comparison works for real ratios, including q = 1. -/
theorem UniformHeat.unit_volume_nat (heat : UniformHeat d B δ) (grow : BallGrowth d μ B δ) :
    ∃ N : ℕ, ∃ T k : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < k ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ q : ℝ, 1 ≤ q →
        ∀ x, k * unitMass μ (δ h) r x ≤ q^N * unitMass μ (δ h) (r/q) x := by
  obtain ⟨n,T,k,_,ht,hi,hk,volume⟩ := heat.unit_volume grow
  refine ⟨⌈n⌉₊,T,k,ht,hi,hk,?_⟩
  intro h hf r hr rt q hq x
  have hq₀ := zero_lt_one.trans_le hq
  have lower := volume h hf r hr rt (r/q) (div_pos hr hq₀) (div_le_self hr.le hq) x
  rw [div_right_comm r q r, div_self hr.ne', one_div, Real.inv_rpow hq₀.le,
    mul_comm k, mul_assoc, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hq₀ n)] at lower
  have power := Real.rpow_le_rpow_of_exponent_le hq (Nat.le_ceil n)
  rw [Real.rpow_natCast] at power
  exact lower.trans (mul_le_mul_of_nonneg_right power measureReal_nonneg)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ X}
  {b : a.Potential} {p : H → b.SameClass}

/-- No enumeration, completeness, or a priori summability of the
eigenfunctions is required. The constant also bounds all finite subsums. -/
theorem SpatialControl.spectral_diagonal [BorelSpace X] [CompactSpace X] [μ.IsOpenPosMeasure]
    (c : SpatialControl d p μ B δ) (density : ∀ h, b.ratio (p h).val = d.F h) :
    ∃ T C : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T →
      ∀ (I : Type*) [DecidableEq I] (e : I → a.Test) (L : I → ℝ),
      (∀ i j, (∫ z, (e i).val z * (e j).val z ∂μ) = if i = j then 1 else 0) →
      (∀ i, 0 ≤ L i) → (∀ i z, b.lcmaTest (p h).val (e i) z = -L i * (e i).val z) →
      ∀ x, Summable (fun i => Real.exp (-r * L i) * (e i).val x ^ 2) ∧
        (∑' i, Real.exp (-r * L i) * (e i).val x ^ 2) ≤ C / unitMass μ (δ h) r x := by
  obtain ⟨T,C,ht,hi,hc,cut⟩ := c.spectral_cutoff density
  obtain ⟨N,U,k,hu,_,hk,volume⟩ := c.heat.unit_volume_nat c.growth
  have pos := div_pos hc hk
  refine ⟨min T U,HeatSpectral.cost N * (C/k),lt_min ht hu,(min_le_left _ _).trans hi,
    mul_pos (HeatSpectral.cost_pos _) pos,?_⟩
  intro h hf r hr rt I inst e L ortho hl eig x
  obtain ⟨rt,ru⟩ := le_min_iff.mp rt
  have hv := c.unitMass_pos hf hr (rt.trans hi) x
  refine HeatSpectral.tsum_le (N := N) (w := fun i => (e i).val x ^ 2) hr hv pos.le hl
    (fun i => sq_nonneg _) ?_
  intro s j
  have hq : 1 ≤ (2 : ℝ)^j := one_le_pow₀ one_le_two
  have small := div_pos hr (zero_lt_one.trans_le hq)
  have fit := (div_le_self hr.le hq).trans rt
  refine (cut h hf _ small fit I (s.filter fun i => L i ≤ 2^j / r) e L
    (fun i _ j _ => ortho i j) (fun i _ => hl i) (fun i hi => ?_) (fun i _ => eig i) x).trans ?_
  · rw [one_div, inv_div]
    exact (Finset.mem_filter.mp hi).2
  · rw [div_le_div_iff₀ (c.unitMass_pos hf small (fit.trans hi) x) hv, mul_assoc (C/k)]
    have bound := mul_le_mul_of_nonneg_left (volume h hf r hr ru _ hq x) pos.le
    rwa [← mul_assoc (C/k) k, div_mul_cancel₀ _ hk.ne'] at bound

end LCMA
