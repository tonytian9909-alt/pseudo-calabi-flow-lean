module

public import PCF.Equation.PressureEvolution
public import PCF.Continuation.CoverAnalysis
public import PCF.CkAlphaEstimate.TranslatedFields

/-! # Construct the common pressure, operator, and moving slice

On smooth states the scalar equation used by Cheng–Tian is recovered
from the equation on the whole positive cone. The LCMA resolvent uses
the same projection and the moving integral. No postulated pressure,
splitting, scalar normalization or elliptic right inverse occurs here.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory.Higher
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (x₀ : X)

section Model
variable (smooth : c.SmoothGeometry) (sol : c.Solvable ν)

theorem scalar_poisson (h : H) (x : X) :
    (c.family.u h).laplacian
      (c.scalar (ι ((c.poisson ν x₀ sol).pressure (c.coord h)))) x =
      (c.family.frame h x).traceRicci - c.family.b.meanScalar ν := by
  rw [← c.lap_represents (c.mem_domain h) (c.realized_coord h),
    c.pressure_lap ν x₀ sol (c.mem_domain h), map_sub, c.canonicalRicci_coord,
    map_smul, c.ev_unit, smul_eq_mul, mul_one]

/-- Only spatial solvability is needed until the parabolic equation is used. -/
def flowModel : CoverModel H a ν ((c.poisson ν x₀ sol).evolution ι c.canonicalLog) where
  toCoverFields := c.fields (c.poisson ν x₀ sol).pressure
  smoothGeometry := smooth
  poisson := c.scalar_poisson ν x₀ sol

def flowSpaces : (c.flowModel ν x₀ smooth sol).Spaces where
  split h := c.movingSplit ν x₀ (c.mem_domain h)
  lap h v x := by
    have e := (c.movingSplit ν x₀ (c.mem_domain h)).symm_apply_eq.mpr
      (c.movingSplit_lap ν x₀ (c.mem_domain h) v).symm
    exact (congrArg (c.ev x) e).trans
      (c.lap_represents (c.mem_domain h) (c.realized_coord h) v x)

end Model

/-- The only frozen analytic input is shared by the pressure solve
and the principal part of the short-time equation. -/
abbrev canonicalModel (smooth : c.SmoothGeometry) (heat : c.FrozenHeat) :=
  c.flowModel ν x₀ smooth (c.solvable_of_heat ν heat)

variable [CompleteSpace E] [CompleteSpace F]

/-- The same proof applies before a heat equation is chosen, given
any proof of solvability of the mean-zero scalar problem. -/
theorem canonicalCoefficients (smooth : c.SmoothGeometry) (sol : c.Solvable ν) :
    (c.flowModel ν x₀ smooth sol).ChartCoefficients :=
  c.chartCoefficients ν x₀ sol (c.flowModel ν x₀ smooth sol) c.ev_unit fun i y hy =>
    c.translated_fields ν x₀ sol (c.flowModel ν x₀ smooth sol) (fun _ => rfl)
      (chartTranslation (a.e i) y hy) smooth.background

theorem canonicalTranslations (smooth : c.SmoothGeometry) (heat : c.FrozenHeat) :
    (c.canonicalModel ν x₀ smooth heat).Translations :=
  CoverModel.Translations.of_charts c.ev_unit
    (c.canonicalCoefficients ν x₀ smooth (c.solvable_of_heat ν heat))

omit [CompleteSpace E] [CompleteSpace F] in
/-- Positive-time regularity up to a given right endpoint, with no
uniform estimates or continuation hypotheses. -/
theorem smooth_through_end (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    {T : ℝ} (ht : 0 ≤ T) {u : ℝ → E} (sol : c.Evolves ν u (Icc 0 T)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ioc 0 T ×ˢ (a.e i).source) := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (c.canonicalTranslations ν x smooth heat).through_end (c.cauchy ν x heat) ht
    ((c.evolves_iff ν x heat _ _).mp sol) i

def canonicalGeometry (smooth : c.SmoothGeometry) (heat : c.FrozenHeat)
    (normalized : ∀ h, c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0) :
    (c.canonicalModel ν x₀ smooth heat).SliceGeometry where
  spaces := c.flowSpaces ν x₀ smooth (c.solvable_of_heat ν heat)
  normalized := normalized
  coefficients := c.canonicalCoefficients ν x₀ smooth (c.solvable_of_heat ν heat)
  gauge _ _ _ := rfl

/-- The remaining static and frozen-equation inputs for the continuation
argument. The exponent is fixed before the trajectory is chosen. -/
structure ContinuationData where
  smooth : c.SmoothGeometry
  heat : c.FrozenHeat
  normalized : ∀ h, c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0
  poincare : UniformMovingPoincare (c.family.b.energyFamily a.cutoffs ν)
  sobolev : UniformMovingSobolev n (c.family.b.energyFamily a.cutoffs ν)
  q : ℝ
  α : ℝ
  hq : 2 * (n : ℝ) < q
  gap : c.lower.β < α
  limit : α ≤ 1 - 2 * (n : ℝ) / q
  gain : c.family.b.PotentialEstimate ν q α c.distance.chartBiLip c.coordinates.pieces

namespace ContinuationData
variable {c ν} (d : c.ContinuationData ν)

abbrev cover := c.canonicalModel ν (Classical.arbitrary X) d.smooth d.heat

def analysis : d.cover.Analysis where
  geometry := c.canonicalGeometry ν (Classical.arbitrary X) d.smooth d.heat d.normalized
  heat u hu D hD := by
    have h : d.cover.IsLaplacian u (c.lap u) := c.lap_chart hu
    rw [hD.unique h]
    exact d.heat.interval ν hu
  poincare := d.poincare
  sobolev := d.sobolev
  q := d.q
  α := d.α
  hq := d.hq
  gap := d.gap
  limit := d.limit
  gain := d.gain

end ContinuationData

end PCF.Flow.CoverChart
