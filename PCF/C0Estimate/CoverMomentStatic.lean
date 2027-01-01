module

public import Kahler.CoverMomentEnergy
public import Kahler.ExponentialGreen
public import PCF.Continuation.NormalizedCriterion
public import PCF.Equation.Volume
import Mathlib.Tactic.Ring

/-! # The weighted moment on one Kähler cover

Use the same chart family for the potential, log density and pressure
as for Cheng–Tian. The trace and mean are independent fields of the
abstract model, so their identifications are recorded explicitly here.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler ContinuationEstimates Set MeasureTheory
open scoped ComplexOrder

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)

def lapF (h : H) := (d.u h).laplacian (m.F h)

def Trace : Prop := ∀ h x, m.trace h x = ((d.family.frame h x).T 0).re

/-- The bound is imposed on the background form before any moving
potential is chosen. Only the lower inequality is needed here. -/
def RicciLower : Prop :=
  ∀ i y, y ∈ (a.e i).source →
    (d.b.chartRicci i y + (m.A : ℂ) • d.b.metric i y).PosSemidef

include d

theorem smoothF (h : H) (i : κ) :
    ContDiffOn ℝ 2 (m.F h ∘ a.e i) (a.e i).source := by
  rw [← d.density]
  exact d.b.smooth_ratio (d.u h) i

theorem smoothPotential (h : H) (i : κ) :
    ContDiffOn ℝ 2 (m.potential h ∘ a.e i) (a.e i).source :=
  ((d.represents h).smooth i).of_le (by norm_num)

theorem contF (h : H) : Continuous (m.F h) := a.continuous_test (d.smoothF h)

theorem contPotential (h : H) : Continuous (m.potential h) :=
  a.continuous_test (d.smoothPotential h)

theorem contP (h : H) : Continuous (m.P h) :=
  a.continuous_test (fun i => (d.pressure h i).of_le (by norm_num))

theorem contWeight (p : ℝ) (h : H) : Continuous (m.weightDensity p h) :=
  (continuous_const.mul
    ((d.contF h).sub (continuous_const.mul (d.contPotential h)))).rexp

theorem contLapV (h : H) : Continuous (m.lapV d.lapF h) := by
  have c := (d.u h).continuous_laplacian (f := m.P h)
    (fun i => (d.pressure h i).of_le (by norm_num))
  rw [d.poisson h _ (m.equation h)] at c
  refine (((d.u h).continuous_laplacian (d.smoothF h)).add c).congr fun x => ?_
  exact (add_sub_assoc _ _ _).symm

theorem lapPotential (tr : d.Trace) (h : H) (x : M) :
    (d.u h).laplacian (m.potential h) x = m.n - m.trace h x := by
  rw [(d.represents h).laplacian, Fintype.card_fin, tr]
  rfl

theorem lapG_eq (tr : d.Trace) (p : ℝ) (h : H) :
    m.lapG p d.lapF h =
      (d.u h).laplacian (fun x => m.F h x - momentSlope m.A p * m.potential h x) := by
  funext x
  rw [(d.u h).laplacian_sub_mul _ (d.smoothF h) (d.smoothPotential h), d.lapPotential tr]
  rfl

theorem contLapG (tr : d.Trace) (p : ℝ) (h : H) : Continuous (m.lapG p d.lapF h) := by
  rw [d.lapG_eq tr]
  exact (d.u h).continuous_laplacian fun i =>
    (d.smoothF h i).sub (contDiffOn_const.mul (d.smoothPotential h i))

theorem ricciLower (tr : d.Trace) (lower : d.RicciLower) (h : H) (x : M) :
    -m.A * m.trace h x ≤ m.ric h x := by
  rw [tr, d.ricci]
  exact d.b.traceRicci_lower (d.u h) lower x

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]

def Mean : Prop := ∀ f : M → ℝ, m.mean f = ∫ x, f x ∂d.b.probability ν

def Normalized : Prop :=
  ∀ h, d.b.aubinMabuchi ν (d.u h) (m.potential h) = 0

variable (mean : d.Mean ν)
include mean

theorem sameMass (h : H) : m.mean (fun x => Real.exp (m.F h x)) = m.mean (fun _ => 1) := by
  rw [mean, mean, ← d.density, (d.represents h).normalized a.cutoffs ν]
  simp

theorem jNonneg (normal : d.Normalized ν) (h : H) : 0 ≤ m.mean (m.potential h) := by
  rw [mean, ← normal h]
  exact ((d.represents h).energy_bounds a.cutoffs ν).2

omit [CompactSpace M] [Nonempty M] in
theorem backgroundAlpha (alpha : AlphaInvariant m.mean d.b.admissible) :
    AlphaInvariant (fun f => ∫ x, f x ∂d.b.probability ν) d.b.admissible := by
  rwa [← show m.mean = _ from funext mean]

/-- Choose the constant on all admissible potentials, before restricting
to the image of the family. Proof irrelevance removes the choice of the
alpha-invariant certificate. -/
def momentConstant (alpha : AlphaInvariant m.mean d.b.admissible) :=
  (d.b.sup_of_alpha ν (d.backgroundAlpha ν mean alpha)).choose

theorem momentConstant_eq (alpha : AlphaInvariant m.mean d.b.admissible)
    (ha : AlphaInvariant (fun f => ∫ x, f x ∂d.b.probability ν) d.b.admissible) :
    d.momentConstant ν mean alpha = (d.b.sup_of_alpha ν ha).choose := rfl

theorem momentConstant_pos (alpha : AlphaInvariant m.mean d.b.admissible) :
    0 < d.momentConstant ν mean alpha :=
  (d.b.sup_of_alpha ν (d.backgroundAlpha ν mean alpha)).choose_spec.1

theorem supPotential_le (alpha : AlphaInvariant m.mean d.b.admissible) (h : H) (x : M) :
    m.potential h x ≤ m.mean (m.potential h) + d.momentConstant ν mean alpha := by
  rw [mean (m.potential h)]
  exact (d.b.sup_of_alpha ν (d.backgroundAlpha ν mean alpha)).choose_spec.2 _
    ⟨_, d.represents h⟩ x

theorem supPotential (alpha : AlphaInvariant m.mean d.b.admissible) :
    ∃ C > 0, ∀ h x, m.potential h x ≤ m.mean (m.potential h) + C :=
  ⟨_,d.momentConstant_pos ν mean alpha,d.supPotential_le ν mean alpha⟩

theorem weightPos (p : ℝ) (h : H) : 0 < m.weightedAt p h := by
  change 0 < m.mean (m.weightDensity p h)
  rw [mean]
  exact compact_integral_pos _ (d.contWeight p h) (fun _ => Real.exp_pos _)

/-- The two expressions for the tilted probability density reduce
the sign to the exponent p−1 in the moving Green identity. -/
theorem byParts (tr : d.Trace) {p : ℝ} (hp : 1 < p) (h : H) :
    m.weightedMean p h (m.lapG p d.lapF h) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (d.weightPos ν mean p h).le
  rw [mean]
  have sign := (d.represents h).tilted_green_nonpos a.cutoffs ν (momentSlope m.A p)
    (sub_nonneg.mpr hp.le)
  simp only [d.density, d.lapPotential tr] at sign
  simp only [weightDensity, momentExponent_eq hp]
  exact sign

end PCF.Flow.Model.InCharts
