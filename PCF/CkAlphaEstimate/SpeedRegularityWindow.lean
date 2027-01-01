module

public import PCF.CkAlphaEstimate.HigherVelocity
public import PCF.Dissipation.CoverEnergyVariation
public import PCF.ShortTime.UniformLocalTheory
public import Kahler.MetricBallNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Speed estimates on arbitrary translated windows

Bound the constant needed to restore the normalized velocity at one
point. All positive-order estimates use the centered pressure equation.
-/
@[expose] public section
namespace PCF.Flow.Model.InCharts
open Kahler Spatial MeasureTheory Set PCF.ParabolicTheory.Higher

variable {H X κ : Type*} [MetricSpace X] {m : Model H X}
  {a : ComplexCover (Fin m.n) κ X} [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  (d : m.InCharts a) (ν : Measure (Point m.n)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)

include mean in
theorem abs_entropy_le {h : H} {B : ℝ} (hf : ∀ x, |m.F h x| ≤ B) : |m.entropy h| ≤ B := by
  have eq : m.entropy h = ∫ x, m.F h x ∂(d.u h).probability ν :=
    d.moving_eq ν mean h (m.F h)
  rw [eq, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (μ := (d.u h).probability ν)
    (f := m.F h) (C := B) (ae_of_all _ hf)).trans (by rw [probReal_univ, mul_one])

include mean in
theorem speed_window (o : X)
    (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν))
    {N : ContinuationEstimates.Norms H m.n} {size : ℕ → H → ℝ} {e : H → ℝ}
    (charts : ChartNorms d.family N size e)
    (ell : Elliptic m.n N.α) (par : Parabolic m.n N.α)
    (B A L ε P : ℝ) (hl : 0 < L) (he : 0 < ε) (hb : 0 ≤ B) (hp' : 0 ≤ P)
    (pressure : ∀ h, (∀ x, |m.F h x| ≤ B) → |m.P h o| ≤ P) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ I, m.Solution φ I → ∀ r, Ico r (r+L) ⊆ I →
      (∀ t ∈ Ico r (r+L), ∀ x, |m.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico r (r+L), N.potential N.α (φ t) ≤ A) →
      ∀ t ∈ Ico (r+ε) (r+L), OnBalls (a.localScalar (m.flowSpeed (φ t))) ∧
        ballNorm (a.localScalar (m.flowSpeed (φ t))) k ≤ C := by
  let w := charts.patches d.pressure_one m.Rbar o a.cutoffs ν hp hs
  obtain ⟨C,hC,est⟩ := w.velocity (charts.spectrum d.pressure_one m.Rbar) ell par
    B A L ε (P+B) hl he (add_nonneg hp' hb) k
  refine ⟨C,hC,?_⟩
  intro φ I sol r sub hf hu t ht
  have bound := hf t ⟨(le_add_of_nonneg_right he.le).trans ht.1,ht.2⟩
  refine est φ I (d.solves sol) r sub ?_ hu t ht (m.P (φ t) o - m.entropy (φ t))
    ((abs_sub _ _).trans (add_le_add (pressure _ bound) (d.abs_entropy_le ν mean bound))) _ ?_
  · change ∀ t ∈ Ico r (r+L), ∀ x, |d.family.F (φ t) x| ≤ B
    rw [show d.family.F = m.F from funext d.density]
    exact hf
  · intro i x hx
    have hx' := charts.charts i (Metric.ball_subset_closedBall hx)
    change m.F (φ t) (a.e i x) + m.P (φ t) (a.e i x) - m.entropy (φ t) =
      Real.log ((d.u (φ t)).metric i x).det.re +
        (m.P (φ t) (a.e i x) - Real.log (d.b.metric i x).det.re - m.P (φ t) o) + _
    rw [← d.density, d.b.ratio_log _ hx']
    ring

end PCF.Flow.Model.InCharts
