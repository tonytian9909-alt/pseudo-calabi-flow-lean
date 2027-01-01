module

public import PCF.LCMA.Balls
import Mathlib.Tactic.Ring

/-! # The L² estimate (5.11) on a compact metric probability space -/

@[expose] public section
noncomputable section
namespace PCF.LCMA

open MeasureTheory Set

variable {H X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)

/-- Testing the weak equation with v gives q, its Dirichlet energy.
The last field is (5.8) and the comparison of the two kinds of balls. -/
structure Tested (s : ScaleParameters) (t : ℝ) (u v : X → ℝ) : Prop where
  cont : Continuous v
  integrable : Integrable (fun x => v x * (u x - v x)) μ
  poincare : ∃ q : ℝ, (∫ x, (v x)^2 ∂μ) ≤ s.P * q ∧
    q = t⁻¹ * ∫ x, v x * (u x - v x) ∂μ
  oscillation : ∀ M E : ℝ, (∀ x, |v x| ≤ M) → 0 ≤ E → (∀ x, |u x - v x| ≤ E) →
    ∃ O : ℝ → ℝ, OscillationRecurrence s.a s.θ s.C s.r₀ M (t⁻¹ * E) O ∧
      ∀ r : ℝ, 0 < r → r ≤ s.r₀ → ∀ x y, dist x y ≤ s.b * r ^ s.κ →
        |v x - v y| ≤ O r

variable [IsProbabilityMeasure μ] {s : ScaleParameters} {t : ℝ} {u v : X → ℝ}

theorem Tested.energy (a : Tested μ s t u v) (ht : 0 < t) {M E : ℝ}
    (hm : ∀ x, |v x| ≤ M) (herr : ∀ x, |u x - v x| ≤ E) :
    (∫ x, (v x)^2 ∂μ) ≤ s.P * (t⁻¹ * E) * M := by
  obtain ⟨q, hp, hq⟩ := a.poincare
  have hi : (∫ x, v x * (u x - v x) ∂μ) ≤ M * E := by
    calc
      _ ≤ ∫ _ : X, M * E ∂μ := by
        apply integral_mono a.integrable (integrable_const _)
        intro x
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul (hm x) (herr x) (abs_nonneg _) ((abs_nonneg _).trans (hm x))
      _ = _ := by simp
  rw [hq] at hp
  apply hp.trans
  convert mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht).le) s.P_nn using 1
  ring

variable [CompactSpace X] [BorelSpace X] [Measure.IsOpenPosMeasure μ] [Nonempty X]

def measuredScales (p : ScaleParameters) : Scales where
  toScaleParameters := p
  vol := ballVolumeFloor μ
  vol_pos := fun _ hr _ => ballVolumeFloor_pos μ hr

theorem Tested.scaleBounds (a : Tested μ s t u v) (ht : 0 < t) {E : ℝ}
    (he : 0 ≤ E) (herr : ∀ x, |u x - v x| ≤ E) :
    ScaleBounds (measuredScales μ s) v (t⁻¹ * E) := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty a.cont.abs.continuousOn
  have hm (x : X) : |v x| ≤ |v p| := hp (mem_univ x)
  obtain ⟨O, hO, hb⟩ := a.oscillation _ E hm he herr
  exact ⟨|v p|, _, O, hm, ⟨p, rfl⟩, a.energy μ ht hm herr,
    ballLower_of_continuous μ a.cont, hO, hb⟩

/-- Upgrade the tested weak equation to all the scale estimates required
by the flow. The ball volume function depends only on μ. -/
theorem scaleResolvent_of_tested {d : Family H X} (h : ResolventFamily d (Tested μ)) :
    ScaleResolvent d := by
  intro B hB
  obtain ⟨p, η, C, he, he₁, hc, hv⟩ := h B hB
  refine ⟨measuredScales μ p, η, C, he, he₁, hc, ?_⟩
  intro g hg u f hu hf t ht ht₁
  obtain ⟨v, w, hpos, hw, hdata⟩ := hv g hg u f hu hf t ht ht₁
  exact ⟨v, w, hpos, hw, fun _ hb err => hdata.scaleBounds μ ht hb err⟩

end PCF.LCMA
