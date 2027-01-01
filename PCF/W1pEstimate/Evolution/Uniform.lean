module

public import PCF.W1pEstimate.Evolution.PressureSobolev
import Mathlib.Tactic.Linarith

/-! # Sobolev bounds independent of the total time

Theorem 4.3 with a bound chosen before the total time.

Use a window of length ε and a waiting time ε/2. It is important that
the estimates are available for translates with the same coefficients.
The subwindow ending at the open right endpoint is allowed.
-/
public section
namespace PCF.ContinuationEstimates
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] {s L σ ℓ ε t : ℝ}

theorem Potential.Window.restrict {μ : ℝ → Measure X} {u : ℝ → X → ℝ} {p V : ℝ}
    (h : Window μ u s L p V) (hl : s ≤ σ) (hr : σ+ℓ ≤ s+L) :
    Window μ u σ ℓ p V := by
  have sub : Ioo σ (σ+ℓ) ⊆ Ioo s (s+L) := Ioo_subset_Ioo hl hr
  exact ⟨fun j hj => h.volume j (sub hj), fun j hj => h.spatial j (sub hj),
    fun j hj => h.nonneg j (sub hj), h.time.mono (Ico_subset_Ico hl hr)⟩

namespace Pressure
variable {b : Parameters} {k : Costs} {w : ℝ → ℝ} {r q : ℝ}
  {a : ℝ → Slice X} {P u : ℝ → X → ℝ}

/-- A single family of tests already gives tests on each subwindow. -/
theorem Tests.restrict (h : Tests b k w r s L a P u) (hl : s ≤ σ) (hr : σ+ℓ ≤ s+L) :
    Tests b k w r σ ℓ a P u := by
  have sub : Ioo σ (σ+ℓ) ⊆ Ioo s (s+L) := Ioo_subset_Ioo hl hr
  obtain ⟨N, v, g, lap⟩ := h.potential
  exact ⟨h.window.restrict hl hr, fun j hj => h.comparison j (sub hj),
    ⟨N, v, ⟨g.window.restrict hl hr, fun j hj => g.compare j (sub hj),
      fun j hj => g.test j (sub hj)⟩, fun j hj => lap j (sub hj)⟩,
    fun j hj => h.continuousP j (sub hj), fun j hj => h.mollify j (sub hj),
    h.time.mono (Ico_subset_Ico hl hr), fun j hj => h.flow j (sub hj)⟩

/-- No endpoint value of the solution at s+L is used. -/
theorem interior_window (he : 0 < ε) (ht : t ∈ Ico (s+ε) (s+L)) :
    ∃ σ, s ≤ σ ∧ σ+ε ≤ s+L ∧ t ∈ Ico (σ+ε/2) (σ+ε) := by
  obtain ⟨h₁, h₂⟩ := ht
  refine ⟨min (t-ε/2) (s+L-ε), le_min (by linarith) (by linarith),
    by linarith only [min_le_right (t-ε/2) (s+L-ε)], ?_, ?_⟩
  · linarith only [min_le_left (t-ε/2) (s+L-ε)]
  · rw [← sub_lt_iff_lt_add, lt_min_iff]
    constructor <;> linarith

variable [CompactSpace X] [BorelSpace X]

/-- A single finite-exponent bound independent of the interval length L.
It suffices to construct tests on the length-ε windows. In particular
the auxiliary u can be chosen separately on each such window. -/
theorem sobolev_of_pressure_approximation_uniform (b : Parameters) (hq : 1 < q) (hp : q ≤ 2*b.p)
    (hw : Modulus w) {ρ : ℝ} (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ r ∈ Ioo 0 ρ, ∀ k : Costs, ∃ D : ℝ, ∀ s L : ℝ, ∀ a : ℝ → Slice X,
      ∀ P g : ℝ → X → ℝ,
      (∀ σ, s ≤ σ → σ+ε ≤ s+L → ∃ u, Tests b k w r σ ε a P u) →
      (∀ t ∈ Ico s (s+L), ∀ x, |(a t).F x| ≤ b.B) →
      (∀ t ∈ Ico s (s+L), Near w b.allowance (P t)) →
      (∀ t ∈ Ioo s (s+L), Continuous (g t) ∧ (∀ x, 0 ≤ g t x) ∧
        (a t).g = fun x => g t x ^ 2) →
      ∀ t ∈ Ico (s+ε) (s+L), Kahler.sobolev (a t).μ q (a t).F (g t) ≤ D := by
  obtain ⟨r, hr, cost⟩ := sobolev_of_pressure_approximation (X := X) b hq hp hw hρ (half_pos he)
  refine ⟨r, hr, fun k => ?_⟩
  obtain ⟨D, est⟩ := cost k ε
  refine ⟨D, ?_⟩
  intro s L a P g tests hf near grad t ht
  obtain ⟨σ, hl, hr', ht'⟩ := interior_window he ht
  obtain ⟨u, test⟩ := tests σ hl hr'
  have sub : Ico σ (σ+ε) ⊆ Ico s (s+L) := Ico_subset_Ico hl hr'
  exact est σ a P u g test (fun j hj => hf j (sub hj)) (fun j hj => near j (sub hj))
    (fun j hj => grad j (Ioo_subset_Ioo hl hr' hj)) t ht'

end Pressure
end PCF.ContinuationEstimates
