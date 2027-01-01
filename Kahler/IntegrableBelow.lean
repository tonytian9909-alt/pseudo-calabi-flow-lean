module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Kahler.HolomorphicError

/-! # Integrability from a one-sided bound

For functions bounded above by a common integrable function, a uniform
lower bound on their integrals controls the nonnegative deficits.
Fatou's lemma passes this bound to the limit without monotonicity.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {u : ℕ → E → ℝ} {f F : E → ℝ} {L : ℝ}

theorem integrable_and_integral_ge_of_tendsto_ae
    (hi : ∀ n, Integrable (u n) μ) (hF : Integrable F μ) (upper : ∀ n, u n ≤ᵐ[μ] F)
    (lower : ∀ n, L ≤ ∫ x, u n x ∂μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ L ≤ ∫ x, f x ∂μ := by
  have pos (n) : 0 ≤ᵐ[μ] (F - u n) := (upper n).mono fun _ h => sub_nonneg.mpr h
  have bound (n) : (∫ x, (F - u n) x ∂μ) ≤ (∫ x, F x ∂μ) - L := by
    rw [integral_sub' hF (hi n)]
    exact sub_le_sub_left (lower n) _
  obtain ⟨int, le⟩ := integral_le_of_tendsto_ae_bound (f := F - f) pos
    (fun n => hF.sub (hi n)) (lim.mono fun _ hx => tendsto_const_nhds.sub hx) bound
  have hf : Integrable f μ := by simpa only [sub_sub_cancel] using hF.sub int
  rw [integral_sub' hF hf] at le
  exact ⟨hf, (sub_le_sub_iff_left _).mp le⟩

theorem integrable_of_tendsto_ae_of_integral_ge
    (hi : ∀ n, Integrable (u n) μ) (hF : Integrable F μ) (upper : ∀ n, u n ≤ᵐ[μ] F)
    (lower : ∀ n, L ≤ ∫ x, u n x ∂μ)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Integrable f μ :=
  (integrable_and_integral_ge_of_tendsto_ae hi hF upper lower lim).1

end Kahler
