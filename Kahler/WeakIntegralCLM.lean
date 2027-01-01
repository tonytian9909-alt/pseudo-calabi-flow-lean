module

public import Kahler.WeakVolumeLimit
public import Kahler.WeightedAverage

/-! # Weak convergence with varying continuous tests

A uniform bound on the masses controls changes in the test in the
supremum norm. For a fixed mass, scalar Cauchy convergence on every test
therefore determines one limiting continuous linear functional, even for
varying tests. No probability normalization is needed.
-/
@[expose] public section
namespace Kahler
open Filter MeasureTheory Set
open scoped Topology

/-- Replace the fixed test by any uniformly convergent family. Control
of the integrals of the one limiting test suffices. -/
theorem tendsto_integral_varying_of_mass_le {M α : Type*}
    [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {l : Filter α} {μ : α → Measure M} {B C : ℝ}
    (fin : ∀ i, IsFiniteMeasure (μ i)) (mass : ∀ i, (μ i).real univ ≤ B)
    {g : α → C(M,ℝ)} {f : C(M,ℝ)} (uniform : Tendsto g l (𝓝 f))
    (fixed : Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 C)) :
    Tendsto (fun i => ∫ x, g i x ∂μ i) l (𝓝 C) := by
  have small : Tendsto (fun i => ∫ x, (g i - f) x ∂μ i) l (𝓝 0) := by
    have bound := (tendsto_iff_norm_sub_tendsto_zero.mp uniform).mul_const B
    rw [zero_mul] at bound
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) bound
    let := fin i
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ (g i - f).norm_coe_le_norm)).trans
      (mul_le_mul_of_nonneg_left (mass i) (norm_nonneg _))
  have both := small.add fixed
  rw [zero_add] at both
  refine both.congr fun i => ?_
  let := fin i
  simp only [← WeightedAverage.integral_apply, map_sub, sub_add_cancel]

theorem exists_integral_clm_limit {M : Type*}
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : ℕ → Measure M) (fin : ∀ i, IsFiniteMeasure (μ i))
    {B : ℝ} (mass : ∀ i, (μ i).real univ = B)
    (hc : ∀ g : C(M,ℝ), CauchySeq (fun i => ∫ x, g x ∂μ i)) :
    ∃ L : C(M,ℝ) →L[ℝ] ℝ, ∀ (g : ℕ → C(M,ℝ)) (f : C(M,ℝ)),
      Tendsto g atTop (𝓝 f) → Tendsto (fun i => ∫ x, g i x ∂μ i) atTop (𝓝 (L f)) := by
  have hB : 0 ≤ B := measureReal_nonneg.trans_eq (mass 0)
  obtain ⟨ν,⟨hν,_,weak⟩,_⟩ := existsUnique_weak_volume_limit μ hB fin mass hc
  refine ⟨WeightedAverage.integral ν,fun g f h => ?_⟩
  rw [WeightedAverage.integral_apply]
  exact tendsto_integral_varying_of_mass_le fin (fun i => (mass i).le) h (weak f)

end Kahler
