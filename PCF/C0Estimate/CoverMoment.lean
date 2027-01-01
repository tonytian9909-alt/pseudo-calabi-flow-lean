module

public import PCF.C0Estimate.CoverMomentEvolution
import Mathlib.Tactic.Ring

/-! # The geometric inputs for the real-exponent moment estimate

The hypotheses are identifications with a single complex cover and
fixed probability volume, Aubin–Mabuchi normalization, a background
Ricci form bound, an alpha-invariant estimate and endpoint continuity.
The estimate for the pressure moment in Lemma 6.4 is a separate step.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory Set

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)

/-- Speed of the density with respect to the fixed background volume.
The last term retains the entropy normalization of (6.2). -/
def weightRate (p : ℝ) (h : H) (x : M) : ℝ :=
  p * (m.weightDensity p h x * m.lapV d.lapF h x) -
    p * m.A * (m.weightDensity p h x * (m.F h x + m.P h x)) +
    p * m.A * m.entropy h * m.weightDensity p h x

theorem weight_deriv (p : ℝ) {φ : ℝ → H} {I : Set ℝ} (sol : m.Solution φ I)
    (t : ℝ) (ht : t ∈ interior I) (x : M) :
    HasDerivAt (fun r => m.weightDensity p (φ r) x) (d.weightRate p (φ t) x) t := by
  have du := (sol.2 t (interior_subset ht) x).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have deriv := (((d.density_deriv sol ht x).sub (du.const_mul m.A)).const_mul p).exp
  convert deriv using 1
  · rfl
  simp only [weightRate, weightDensity, momentExponent, PCF.velocity, Pi.sub_apply]
  ring

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)
include mean

theorem weighted_variation (p : ℝ) (endpoints : d.ThroughBoundary) :
    Variation m (m.weightedAt p) (fun h => m.mean (d.weightRate p h)) := by
  refine d.integral_variation ν mean (m.weightDensity p) (d.weightRate p) ?_ ?_
    (fun _ _ sol => d.weight_deriv p sol)
  · intro φ I hs
    exact (continuousOn_const.mul ((endpoints.density φ I hs).sub
      (continuousOn_const.mul (endpoints.potential φ I hs)))).rexp
  · intro φ I hs i
    exact (contDiffOn_const.mul ((d.jointF_one hs i).sub
      (contDiffOn_const.mul (d.jointPotential_one hs i)))).exp

theorem weightRate_div (p : ℝ) (h : H) :
    m.mean (d.weightRate p h) / m.weightedAt p h = m.logMomentRate p d.lapF h := by
  have hw := d.contWeight p h
  have pos := d.weightPos ν mean p h
  change 0 < m.mean (m.weightDensity p h) at pos
  rw [mean] at pos
  let μ := d.b.probability ν
  have int {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia := (int (hw.mul (d.contLapV h))).const_mul p
  have ib := (int (hw.mul ((d.contF h).add (d.contP h)))).const_mul (p*m.A)
  have ic := (int hw).const_mul (p*m.A*m.entropy h)
  have w : m.weightedAt p h = ∫ x, m.weightDensity p h x ∂μ := mean _
  rw [w, mean, logMomentRate, weightedMean, weightedMean, mean, mean, w]
  unfold weightRate
  simp only [Pi.mul_apply, Pi.add_apply] at ia ib
  rw [integral_add (ia.sub' ib) ic, integral_sub ia ib, integral_const_mul, integral_const_mul,
    integral_const_mul]
  rw [add_div, sub_div, mul_div_cancel_right₀ _ pos.ne', mul_div_assoc, mul_div_assoc (p*m.A)]

/-- The logarithmic first variation in (6.25), before using the
pressure estimate, Jensen's inequality or the Ricci bound. -/
theorem firstVariation (p : ℝ) (endpoints : d.ThroughBoundary) :
    Variation m (m.logIAt p) (m.logMomentRate p d.lapF) := by
  intro φ I sol s t sub
  obtain ⟨cont, diff⟩ := d.weighted_variation ν mean p endpoints φ I sol s t sub
  refine ⟨cont.log (fun _ _ => (d.weightPos ν mean p _).ne'), ?_⟩
  intro r hr
  rw [← d.weightRate_div ν mean p]
  exact (diff r hr).log (d.weightPos ν mean p _).ne'

variable (alpha : AlphaInvariant m.mean d.b.admissible)

def momentGeometry (tr : d.Trace) (lower : d.RicciLower)
    (normal : d.Normalized ν) (endpoints : d.ThroughBoundary)
    {C : ℝ} (hc : d.momentConstant ν mean alpha ≤ C) {p : ℝ} (hp : 1 < p) :
    MomentGeometry m C p where
  order := hp
  lapF := d.lapF
  contF := d.contF
  contP := d.contP
  contPotential := d.contPotential
  contLapV := d.contLapV
  contLapG := d.contLapG tr p
  sameMass := d.sameMass ν mean
  jNonneg := d.jNonneg ν mean normal
  supPotential h x := (d.supPotential_le ν mean alpha h x).trans
    (add_le_add le_rfl hc)
  ricciLower := d.ricciLower tr lower
  byParts := d.byParts ν mean tr hp
  firstVariation := d.firstVariation ν mean p endpoints

def momentData (tr : d.Trace) (lower : d.RicciLower)
    (normal : d.Normalized ν) (endpoints : d.ThroughBoundary)
    {C : ℝ} (hc : d.momentConstant ν mean alpha ≤ C) {p : ℝ} (hp : 1 < p) : MomentData m C p :=
  (d.momentGeometry ν mean alpha tr lower normal endpoints hc hp).of_volume (d.b.probability ν) mean

end PCF.Flow.Model.InCharts
