module

public import Kahler.Sobolev.SobolevMetric
public import Kahler.Sobolev.MorreyCover
public import Kahler.PotentialEstimate
public import Kahler.BackgroundConnected
public import Kahler.Sobolev.MorreyDimension
import Kahler.VolumeUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Chen–He §4, estimate (4.2), in the background mean gauge

The only cited implication is a W³ᵠ bound on compact coordinate sets.
Its input uses the real differential norm of the log volume ratio. The
Morrey exponent, the change of gauge and the passage to the finite chart
norm are proved here. The equation is static throughout.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Morrey
open scoped ContDiff

variable {n : ℕ} {κ X : Type*} [Fintype κ] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover (Fin n) κ X}
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {q α : ℝ}

namespace Potential

/-- Smooth case of Chen–He (4.2), arXiv:1004.0543, p. 14.
All four unrooted q-moments are computed in the same chart. Their
common bound is fixed before choosing the potential. This formulation
includes the localization of the background Sobolev bound to classical
derivatives in each fixed chart and the fixed choice of Haar unit. -/
def ChenHeW3 (b : a.Potential) (q : ℝ) : Prop :=
  ConnectedSpace X → b.Smooth → 0 < n → 2 * (n : ℝ) < q →
    ∀ C : ℝ, ∀ i (D : Set (Fin n → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ u φ, b.Represents u φ → a.SmoothScalar φ →
        (∫ x, φ x ∂b.volume ν) = 0 →
        sobolev (b.volume ν) q (b.ratio u) (b.differentialNorm (b.ratio u)) ≤ C →
        ThirdBound ν D q A (φ ∘ a.e i)

variable [ConnectedSpace X] {b : a.Potential}

/-- Translate the zero of the potential without changing the density.
The size of the translation is controlled by the mean-zero estimate. -/
theorem ChenHeW3.energy_bound (ref : b.ChenHeW3 ν q) (hb : b.Smooth) (hn : 0 < n)
    (hq : 2 * (n : ℝ) < q) (ha : 0 < α) (gap : α ≤ 1 - 2 * (n : ℝ) / q)
    (lip : ∀ i, ChartBiLip (a.e i)) (w : a.Partition) (C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u φ, b.Represents u φ → a.SmoothScalar φ →
      b.aubinMabuchi ν u φ = 0 →
      sobolev (b.volume ν) q (b.ratio u) (b.length (b.ratio u)) ≤ C →
      ∀ hf : ∀ i, ContDiffOn ℝ 3 (φ ∘ a.e i) (a.e i).source,
        Partition.holderNorm lip hf w α ≤ 2 * L := by
  have lt := morrey_lt_one hn hq gap
  have one : 1 ≤ q := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let P (ψ : X → ℝ) := a.SmoothScalar ψ ∧ (∫ x, ψ x ∂b.probability ν) = 0 ∧
    ∃ v, b.Represents v ψ ∧
      sobolev (b.volume ν) q (b.ratio v) (b.differentialNorm (b.ratio v)) ≤ Real.sqrt 2 * C
  have caps (i : κ) (D : Set (Fin n → ℂ)) (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ, P ψ → ThirdBound ν D q A (ψ ∘ a.e i) := by
    obtain ⟨A,hA,cap⟩ := ref inferInstance hb hn hq (Real.sqrt 2 * C) i D hd sub
    refine ⟨A,hA,fun ψ ⟨sm,z,v,p,h⟩ => cap v ψ p sm ?_ h⟩
    rw [← b.inVolumeUnits_probability ν, b.integral_inVolumeUnits, z, mul_zero]
  obtain ⟨L,hL,bound⟩ := w.holderNorm_bound ν lip one ha lt
    (by rwa [morrey_exponent]) P caps
  refine ⟨L,hL,energy_bound_of_mean ν lip w ha lt ?_⟩
  intro v ψ p sm z h hf
  refine bound ψ ⟨sm,z,v,p,?_⟩ hf
  exact (b.sobolev_real_le _ (zero_lt_one.trans_le one).ne' (b.smooth_ratio v)).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

omit [ConnectedSpace X] in
/-- The two-jet estimate needed for a compact restart. The order of
the Sobolev input can be chosen before specifying the initial value. -/
theorem ChenHeW3.potentialEstimate [Nonempty X] (ref : b.ChenHeW3 ν q)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (hq : 2 * (n : ℝ) < q) (ha : 0 < α) (gap : α ≤ 1 - 2 * (n : ℝ) / q)
    (w : a.Partition) : b.PotentialEstimate ν q α hd.chartBiLip w := by
  let := hd.connected
  intro C
  obtain ⟨L,hL,cap⟩ := ref.energy_bound ν hb hn hq ha gap hd.chartBiLip w C
  exact ⟨_,mul_nonneg zero_le_two hL,cap⟩

end Potential
end Kahler.ComplexCover
