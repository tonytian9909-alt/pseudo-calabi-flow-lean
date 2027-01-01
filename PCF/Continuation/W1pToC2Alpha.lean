module

public import PCF.Continuation.EquationAndNorms
import Mathlib.Tactic.Linarith

/-! # From a weighted gradient bound to interior C²ᵅ

Cheng–Tian §4. From a weighted gradient bound to interior C²ᵅ. -/

@[expose] public section
namespace PCF.ContinuationEstimates
open Set

variable {H X : Type*}

/-- Remove a positive time weight without taking a fractional root. -/
theorem away_from_zero {p γ t ε y K : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ)
    (he : 0 < ε) (ht : ε ≤ t) (hw : t ^ γ * y ^ p ≤ K) :
    y ≤ max 1 (K / ε ^ γ) := by
  rcases le_total y 1 with hy | hy
  · exact hy.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos he γ), mul_comm]
  exact (mul_le_mul (Real.rpow_le_rpow he.le ht hγ) (Real.self_le_rpow_of_one_le hy hp)
    (zero_le_one.trans hy) (Real.rpow_nonneg (he.le.trans ht) _)).trans hw

variable [PseudoMetricSpace X]

/-- The static comparison (Corollary 4.2) in the chosen normalization. -/
def Comparison (d : Equation H X) (a : Norms H d.n) : Prop :=
  ∀ B D : ℝ, ∃ C : ℝ, ∀ h, (∀ x, |d.F h x| ≤ B) →
    a.grad a.p h ≤ D → a.background a.q h ≤ C

/-- Inputs (4.147) at a chosen high exponent p, the moving-to-fixed
Sobolev comparison in the chosen normalization. Both are project obligations. -/
structure GradientEstimates (d : Equation H X) (a : Norms H d.n) : Prop where
  weighted : ∀ B : ℝ, 0 ≤ B → ∃ δ : ℝ, 0 < δ ∧ ∀ w, Modulus w →
    ∀ L : ℝ, 0 < L → ∃ γ K : ℝ, 0 < γ ∧
      ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ I →
        (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ B) →
        (∀ t ∈ Ico s (s+L), Near w δ (d.P (φ t))) →
        ∀ t ∈ Ioo s (s+L), (t-s) ^ γ * a.grad a.p (φ t) ^ a.p ≤ K
  comparison : Comparison d a

/-- Assemble project estimates with a single spatial reference. -/
structure Analysis (d : Equation H X) (a : Norms H d.n) : Prop extends GradientEstimates d a where
  chenHe : Kahler.External.ChenHe d.n a.q a.α a.background a.potential

variable {d : Equation H X} {a : Norms H d.n}
namespace GradientEstimates
variable (r : GradientEstimates d a)
include r

/-- Theorem 4.3 at the fixed large p needed by Lemma 4.6. Only one δ
is required, chosen before the modulus and the window. -/
theorem gradient (B : ℝ) (hb : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, Modulus w → ∀ L ε : ℝ, 0 < L → 0 < ε →
    ∃ D : ℝ, ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ I →
      (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico s (s+L), Near w δ (d.P (φ t))) →
      ∀ t ∈ Ico (s+ε) (s+L), a.grad a.p (φ t) ≤ D := by
  obtain ⟨δ, hδ, hw⟩ := r.weighted B hb
  refine ⟨δ, hδ, ?_⟩
  intro w hm L ε hl he
  obtain ⟨γ, K, hγ, h⟩ := hw w hm L hl
  refine ⟨max 1 (K / ε ^ γ), ?_⟩
  intro φ I sol s sub hf near t ht
  exact away_from_zero a.p_gt.le hγ.le he (le_sub_iff_add_le'.mpr ht.1)
    (h φ I sol s sub hf near t ⟨(lt_add_of_pos_right _ he).trans_le ht.1, ht.2⟩)

end GradientEstimates

namespace Analysis
variable (r : Analysis d a)
include r

/-- Corollary 4.2 and Theorem 4.2, uniformly for arbitrary slices. -/
theorem c2_of_gradient (B D : ℝ) :
    ∃ A : ℝ, ∀ h, (∀ x, |d.F h x| ≤ B) →
      a.grad a.p h ≤ D → a.potential a.α h ≤ A := by
  obtain ⟨C, hC⟩ := r.comparison B D
  obtain ⟨A, hA⟩ := r.chenHe a.q_gt C
  exact ⟨A, fun h hf hg => hA h (hC h hf hg)⟩

/-- Uniform interior bound on translated intervals of length L. -/
theorem interior (B : ℝ) (hb : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, Modulus w → ∀ L ε : ℝ, 0 < L → 0 < ε →
    ∃ A : ℝ, ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ I →
      (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico s (s+L), Near w δ (d.P (φ t))) →
      ∀ t ∈ Ico (s+ε) (s+L), a.potential a.α (φ t) ≤ A := by
  obtain ⟨δ, hδ, h⟩ := r.toGradientEstimates.gradient B hb
  refine ⟨δ, hδ, ?_⟩
  intro w hw L ε hl he
  obtain ⟨D, hD⟩ := h w hw L ε hl he
  obtain ⟨A, hA⟩ := r.c2_of_gradient B D
  refine ⟨A, ?_⟩
  intro φ I sol s sub hf near t ht
  exact hA _ (hf t ⟨(le_add_of_nonneg_right he.le).trans ht.1, ht.2⟩)
    (hD φ I sol s sub hf near t ht)

end Analysis
end PCF.ContinuationEstimates
