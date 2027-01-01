module

public import Kahler.SmoothingScale
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Finite sampling and a common approximation scale

Nonnegative weights summing to one control the pointwise error. The
seminorm estimate only needs the image of the constant one to lie in
the kernel. Neither estimate requires smoothness or a manifold.
-/
@[expose] public section
noncomputable section
namespace Kahler
namespace FiniteSampling

variable {ι X V : Type*} [Fintype ι]

/-- Only samples with nonzero weight affect the error at a point. -/
theorem error {x η : ℝ} {ρ v : ι → ℝ} (hn : ∀ i, 0 ≤ ρ i) (h₁ : ∑ i, ρ i = 1)
    (hv : ∀ i, ρ i ≠ 0 → |x - v i| ≤ η) : |x - ∑ i, v i * ρ i| ≤ η := by
  have he : x - ∑ i, v i * ρ i = ∑ i, (x - v i) * ρ i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, mul_one]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, η * ρ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : ρ i = 0
      · simp [hi]
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_right (hv i hi) (hn i)
    _ = η := by rw [← Finset.mul_sum, h₁, mul_one]

variable [AddCommGroup V] [Module ℝ V] (ψ : ι → V) (c : ι → X)

/-- The sampled function need not be continuous. -/
def sample : (X → ℝ) →ₗ[ℝ] V where
  toFun v := ∑ i, v (c i) • ψ i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem sample_apply (v : X → ℝ) : sample ψ c v = ∑ i, v (c i) • ψ i := rfl

variable (v : X → ℝ) (d : Seminorm ℝ V) (hd : d (sample ψ c 1) = 0)

include hd

/-- Subtract one number from every sample. No size restriction is needed
on coefficients of terms annihilated by the seminorm. -/
theorem bound {b B : ℝ} (hv : ∀ i, d (ψ i) ≠ 0 → |v (c i) - b| ≤ B) :
    d (sample ψ c v) ≤ B * ∑ i, d (ψ i) := by
  have h := le_map_add_map_sub d (sample ψ c v) (b • sample ψ c 1)
  rw [map_smul_eq_mul, hd, mul_zero, zero_add, ← map_smul, ← map_sub] at h
  refine h.trans ?_
  rw [sample_apply, Finset.mul_sum]
  refine (Finset.map_sum_le_sum d _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul_eq_mul, Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  by_cases hi : d (ψ i) = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right (hv i hi) (apply_nonneg _ _)

theorem oscillation_bound {B : ℝ} (hv : ∀ x y, |v x - v y| ≤ B) :
    d (sample ψ c v) ≤ B * ∑ i, d (ψ i) := by
  rcases isEmpty_or_nonempty X with h | h
  · exact bound ψ c v d hd (b := 0) fun i => isEmptyElim (c i)
  · exact bound ψ c v d hd (b := v h.some) fun i _ => hv (c i) h.some

end FiniteSampling

namespace SmoothingScale
open Set Metric

/-- Obtain a scale from a uniform approximation bound at each radius.
Choose the cost using a diameter bound on oscillation, then reduce the
radius until both derivative budgets exceed that cost. -/
theorem of_approximation {X V : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (val : V → X → ℝ) (d : V → ℝ) (cont : ∀ f, Continuous (val f))
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {w : ℝ → ℝ} (hw : Modulus w)
    (approx : ∀ {σ B : ℝ}, 0 < σ → 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → ℝ,
      (∀ x y, dist x y ≤ σ → |v x - v y| ≤ δ) → (∀ x y, |v x - v y| ≤ B) →
      ∃ f : V, (∀ x, |v x - val f x| ≤ δ) ∧ d f ≤ C) :
    ∃ s : SmoothingScale w δ, s.r < ρ ∧ s.W s.r = δ ∧ s.Smooths val d := by
  obtain ⟨σ, hσ, he⟩ := hw.radius hδ hρ
  let B := max (w (diam (univ : Set X))) δ
  have hB : 0 ≤ B := hδ.le.trans (le_max_right _ _)
  obtain ⟨C, hc, smooth⟩ := approx hσ.1 hB
  obtain ⟨s, hr, eq, hW, h₁, h₂⟩ := exists_after_bound hw hδ hσ.1 he hc hρ
  refine ⟨s, hr, eq, fun v hv => ?_⟩
  have aux (x y : X) {t : ℝ} (h : dist x y ≤ t) : |v x - v y| ≤ max (w t) δ :=
    (hv x y).trans ((hW _).trans
      (max_le_max (hw.monotone dist_nonneg (dist_nonneg.trans h) h) le_rfl))
  have nearBound (x y : X) (h : dist x y ≤ σ) : |v x - v y| ≤ δ :=
    (aux x y h).trans (max_le he le_rfl)
  have farBound (x y : X) : |v x - v y| ≤ B :=
    aux x y (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
  obtain ⟨f, hf, df⟩ := smooth v nearBound farBound
  exact ⟨f, cont f, fun x => (hf x).trans eq.symm.le, df.trans_lt h₁, df.trans_lt h₂⟩

end SmoothingScale
end Kahler
