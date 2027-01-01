module

public import PCF.C0Estimate.StaticReferences
public import PCF.Dissipation.CoverEnergy
public import Kahler.CoverAlpha

/-! # Density moments on a Kähler cover

Theorem 6.2 on a Kähler cover.

The envelope references, the zero-energy slice and endpoint continuity
suffice for every order. This file does not require moving Sobolev
inequalities, a waiting-time estimate, or the Cheng–Tian criterion.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} {c : CoverModel H a ν G}

def envelopes (c : CoverModel H a ν G) {b : ℝ}
    (w : EnvelopePair c.model b) : EnvelopeGeometry c.model b where
  toEnvelopePair := w
  unit := by rw [c.mean]; simp
  centered := c.centered

/-- Restrict the full K-energy to the normalized endpoints. The
interpolating segment is allowed to leave this slice. -/
theorem mabuchi_of_normalized (normal : c.charts.Normalized ν (haar := haar)) :
    c.charts.MabuchiFormula ν (haar := haar) := by
  have origin (h : H) : c.model.entropy h - c.model.mabuchi h =
      c.family.b.ricciPrimitive ν c.family.b (c.family.u h) (c.family.φ h) :=
    c.family.b.entropy_sub_mabuchi ν (c.family.u h) (normal h)
  refine Model.InCharts.MabuchiFormula.mk (haar := haar) origin (fun h k => ?_)
  rw [origin, origin]
  exact (c.family.represents h).ricciPrimitive_cocycle a.cutoffs ν
    (c.family.represents k) c.background

variable (c)

theorem alpha : AlphaInvariant c.model.mean c.family.b.admissible :=
  c.invariant.admissible

theorem integrability (i : Bool) : AlphaInvariant c.model.mean (a.UpperTest (c.backgroundForm i)) :=
  c.invariant.compare (add_pos_of_pos_of_nonneg c.positive c.size.nonneg) (c.size.form_upper i)

/-- This common bound depends only on the fixed geometry and its
alpha invariant. Neither a window nor a solution is an argument. -/
def constant : ℝ :=
  max (c.charts.momentConstant ν (haar := haar) c.mean c.alpha)
      (c.charts.entropyComparisonConstant ν (haar := haar) c.mean c.alpha)

/-- The same two background choices work after replacing the family of
states, the time interval or the pressure gauge. -/
theorem constant_eq_background
    (ha : AlphaInvariant (fun f => ∫ x, f x ∂c.family.b.probability ν) c.family.b.admissible) :
    let B := (c.family.b.sup_of_alpha ν ha).choose
    let L := c.family.b.uniform_traceRicci.choose
    c.constant = max B (1 + L * (n : ℝ) * (2 * B + n + 2)) := rfl

theorem bound : c.charts.momentConstant ν (haar := haar) c.mean c.alpha ≤ c.constant :=
  le_max_left _ _

section
variable (normal : c.charts.Normalized ν (haar := haar)) (endpoints : c.charts.ThroughBoundary)

def geometryAt {p : ℝ} (hp : 1 < p) : MomentGeometry c.model c.constant p :=
  c.charts.momentGeometry ν (haar := haar) c.mean c.alpha c.trace c.size.lowerA
    normal endpoints c.bound hp

def energyInputs (formula : c.charts.MabuchiFormula ν (haar := haar)) :
    EnergyInputs c.model c.constant :=
  c.charts.energyInputs_of_le ν (haar := haar) c.mean normal c.alpha
    c.centered endpoints formula (le_max_right _ _)

end

namespace ContactEstimates
variable {c} (e : c.ContactEstimates) (normal : c.charts.Normalized ν (haar := haar))
  (endpoints : c.charts.ThroughBoundary)

def envelopeInputs {p : ℝ} (data : MomentData c.model c.constant p) :
    EnvelopeInputs c.model c.constant :=
  EnvelopeInputs.of_literature
    (c.envelopes (e.obstacles.pair normal c.alpha c.bound))
    data e.obstacles.normalization c.integrability e.trudinger.moserTrudinger

/-- All constants are fixed before any interval or trajectory. -/
def momentEstimates {p : ℝ} (hp : 1 < p) : MomentEstimates c.model p :=
  let energy := c.energyInputs normal endpoints (mabuchi_of_normalized normal)
  let data := (c.geometryAt normal endpoints hp).of_volume _ c.mean
  energy.momentEstimates ((e.envelopeInputs normal data).toMomentInputs data energy)

end ContactEstimates
end PCF.Flow.CoverModel
