module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IsLUB

/-! # Attainment of a nonnegative integral

The compactness hypothesis concerns almost everywhere convergence of
the integrands. No topology on the admissible parameters is required.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

/-- Fatou's lemma when the integrals have a finite real limit. -/
theorem integral_le_of_tendsto_ae {μ : Measure X} {F : ℕ → X → ℝ} {f : X → ℝ} {c : ℝ}
    (hn : ∀ n, 0 ≤ᵐ[μ] F n) (hi : ∀ n, Integrable (F n) μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (cost : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 c)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c := by
  have nn : 0 ≤ᵐ[μ] f := by
    filter_upwards [lim, ae_all_iff.mpr hn] with x hx hnx
    exact ge_of_tendsto hx (Eventually.of_forall hnx)
  have hc : 0 ≤ c := ge_of_tendsto cost (Eventually.of_forall fun n => integral_nonneg_of_ae (hn n))
  have upper : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal c := by
    have conv : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop
        (𝓝 (ENNReal.ofReal c)) := by
      simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
      exact ENNReal.tendsto_ofReal cost
    refine le_trans (lintegral_congr_ae ?_).le
      ((lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans_eq conv.liminf_eq)
    filter_upwards [lim] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
  have meas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) lim
  have int := (lintegral_ofReal_ne_top_iff_integrable meas nn).mp
    (upper.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal int nn, ENNReal.ofReal_le_ofReal_iff hc] at upper
  exact ⟨int, upper⟩

/-- Minimize over the integrable competitors only. This excludes
spurious zero costs from the totalized Bochner integral. -/
theorem exists_integral_minimum {T : Type*} (μ : Measure X) (F : T → X → ℝ) (S : Set T)
    (hnn : ∀ t ∈ S, 0 ≤ᵐ[μ] F t) (seed : ∃ t ∈ S, Integrable (F t) μ)
    (seq : ∀ u : ℕ → T, (∀ n, u n ∈ S) → (∀ n, Integrable (F (u n)) μ) →
      (∃ C : ℝ, ∀ n, (∫ x, F (u n) x ∂μ) ≤ C) →
      ∃ t ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => F (u (φ n)) x) atTop (𝓝 (F t x))) :
    ∃ t ∈ S, Integrable (F t) μ ∧ ∀ v ∈ S, Integrable (F v) μ →
      (∫ x, F t x ∂μ) ≤ ∫ x, F v x ∂μ := by
  let A := {r : ℝ | ∃ v ∈ S, Integrable (F v) μ ∧ (∫ x, F v x ∂μ) = r}
  obtain ⟨v, hv, iv⟩ := seed
  have ne : A.Nonempty := ⟨_, v, hv, iv, rfl⟩
  have lower : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, _, rfl⟩
    exact integral_nonneg_of_ae (hnn t ht)
  obtain ⟨r, anti, lim, mem⟩ := exists_seq_tendsto_sInf ne lower
  choose u hu iu eq using mem
  have bound (n) : (∫ x, F (u n) x ∂μ) ≤ r 0 := (eq n).trans_le (anti (Nat.zero_le _))
  obtain ⟨t, ht, φ, mono, conv⟩ := seq u hu iu ⟨_, bound⟩
  have cost : Tendsto (fun n => ∫ x, F (u (φ n)) x ∂μ) atTop (𝓝 (sInf A)) := by
    simp_rw [eq]
    exact lim.comp mono.tendsto_atTop
  obtain ⟨int, min⟩ := integral_le_of_tendsto_ae
    (fun n => hnn _ (hu (φ n))) (fun n => iu (φ n)) conv cost
  exact ⟨t, ht, int, fun w hw iw => min.trans (csInf_le lower ⟨w, hw, iw, rfl⟩)⟩

end Kahler
