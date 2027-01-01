module

public import PCF.Dissipation.CoverEnergyFormula
import Mathlib.Tactic.Ring

/-! # Energy estimates for the normalized pseudo-Calabi flow on a complex cover

All three quadratic quantities use the same Laplacian and probability
volume. The entropy and the Ricci term are differentiated separately.
Their difference is evaluated by the Poisson equation and Green's formula.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler Set MeasureTheory

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]
  (mean : d.Mean ν) (normal : d.Normalized ν) (alpha : AlphaInvariant m.mean d.b.admissible)
  (center : ∀ h, m.moving h (m.P h) = 0)
  (endpoints : d.ThroughBoundary) (formula : d.MabuchiFormula ν)

include mean center

theorem energy_derivative_eq (h : H) :
    (∫ x, m.F h x * m.lapV d.lapF h x ∂(d.u h).probability ν) -
      (∫ x, m.flowSpeed h x * m.ric h x ∂(d.u h).probability ν) = -d.diss ν h := by
  let μ := (d.u h).probability ν
  have i {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cv := a.continuous_test (d.smoothSpeed h)
  have cf : Continuous (d.lapF h) := (d.u h).continuous_laplacian (d.smoothF h)
  have cr : Continuous (m.ric h) := by
    have e : m.ric h = fun x => d.lapF h x + m.Rbar - m.lapV d.lapF h x := by
      funext x
      rw [lapV, sub_sub_cancel]
    rw [e]
    exact (cf.add continuous_const).sub (d.contLapV h)
  have iv : Integrable (fun x => m.flowSpeed h x * m.lapV d.lapF h x) μ :=
    i (cv.mul (d.contLapV h))
  have ir : Integrable (fun x => m.flowSpeed h x * m.ric h x) μ := i (cv.mul cr)
  have iff' : Integrable (fun x => m.flowSpeed h x * d.lapF h x) μ := i (cv.mul cf)
  have e : (∫ x, m.F h x * m.lapV d.lapF h x ∂μ) = ∫ x, m.flowSpeed h x * d.lapF h x ∂μ := by
    rw [← d.lapSpeed]
    exact neg_injective ((d.u h).pairing_comm a.cutoffs ν (d.smoothF h) (d.smoothSpeed h))
  have f (x) : m.flowSpeed h x * d.lapF h x - m.flowSpeed h x * m.ric h x =
      m.flowSpeed h x * m.lapV d.lapF h x - m.Rbar * m.flowSpeed h x := by
    rw [lapV]
    ring
  rw [e, ← integral_sub iff' ir]
  simp_rw [f]
  rw [integral_sub iv ((i cv).const_mul _), integral_const_mul, d.speed_zero ν mean center,
    mul_zero, sub_zero, diss, ← (d.u h).pairing_self a.cutoffs ν (d.smoothSpeed h),
    ComplexCover.Potential.pairing, neg_neg, d.lapSpeed]

include endpoints formula in
theorem dissipation : External.EnergyDissipation m (d.diss ν) := by
  intro φ I sol s t sub
  obtain ⟨ce, de⟩ := d.entropy_variation ν mean endpoints φ I sol s t sub
  obtain ⟨ct, dt⟩ := d.twist_variation ν endpoints formula φ I sol s t sub
  have e : m.mabuchi ∘ φ =
      m.entropy ∘ φ - (fun h => m.entropy h - m.mabuchi h) ∘ φ := by
    funext r
    simp
  rw [e]
  refine ⟨ce.sub ct, fun r hr => ?_⟩
  dsimp only
  rw [← d.energy_derivative_eq ν mean center]
  exact (de r hr).sub (dt r hr)

/-- The comparison constant can be enlarged to match the one used in
the moment and envelope estimates. -/
def energyInputs_of_le {b : ℝ} (hb : d.entropyComparisonConstant ν mean alpha ≤ b) :
    EnergyInputs m b where
  bpos := (d.entropyComparisonConstant_pos ν mean alpha).trans_le hb
  diss := d.diss ν
  mixed := d.mixed ν
  grad := d.grad ν
  diss_nonneg h := (d.u h).dirichlet_nonneg ν _
  cauchy h := (d.u h).pairing_sq_le a.cutoffs ν (d.smoothPotential h) (d.smoothSpeed h)
  grad_nonneg h := (d.u h).dirichlet_nonneg ν _
  grad_le h := (d.aubin ν mean normal h).2.2
  compareJ h := (d.aubin ν mean normal h).1
  compareGap h := (d.aubin ν mean normal h).2.1
  chen h := (d.chen_bound ν mean alpha normal formula h).trans
    (mul_le_mul_of_nonneg_right hb (add_nonneg zero_le_one (d.jNonneg ν mean normal h)))
  dissipation := d.dissipation ν mean center endpoints formula
  gapVariation := d.gap_variation ν mean center endpoints

def energyInputs : EnergyInputs m (d.entropyComparisonConstant ν mean alpha) :=
  d.energyInputs_of_le ν mean normal alpha center endpoints formula le_rfl

end PCF.Flow.Model.InCharts
