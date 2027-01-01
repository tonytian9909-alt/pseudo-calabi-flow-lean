module

public import PCF.Equation.PressureShift
public import PCF.Linearization.Poisson
import PCF.Equation.Poisson.CanonicalTransport

/-! # Changing the pressure on the actual spatial chart

Use the same elliptic equation in the fixed quotient in either gauge.
The exponential normalization uses the background probability, so
the right hand side of Chen–Zheng (3.7) is one.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The volume V in (3.7) has been divided out on both sides. -/
def exponentialGauge : Normalization c.domain c.unit :=
  Normalization.exponential (c.family.b.probability ν) (c.scalar.comp ι) c.domain c.scalar_unit 1

theorem exponentialGauge_zero (u p : E) :
    (c.exponentialGauge ν).value (u,p) = 0 ↔
      (∫ x, Real.exp (c.ev x (ι p)) ∂c.family.b.probability ν) = 1 :=
  Normalization.exponential_zero (c.family.b.probability ν) (c.scalar.comp ι)
    c.scalar_unit one_pos u p

variable (x₀ : X) (sol : c.Solvable ν) {u : E}

abbrev exponentialPoisson :=
  (c.poisson ν x₀ sol).regauge (c.exponentialGauge ν)

/-- Invariance under adding a spatial constant to the potential is
independent of the scalar gauge on the pressure, provided that gauge
itself is invariant under this operation. -/
theorem regauge_translation (N : Normalization c.domain c.unit)
    (inv : ∀ u ∈ c.domain, ∀ k : ℝ, ∀ p, N.value (u - k • c.unit,p) = N.value (u,p)) :
    Translation (((c.poisson ν x₀ sol).regauge N).evolution ι c.canonicalLog) c.unit := by
  let := c.completeStrong
  let := c.completeWeak
  apply Poisson.translation
  · intro u hu k
    simpa only [neg_smul, sub_neg_eq_add] using! c.sub_mem hu (-k)
  · intro u hu k
    simpa only [neg_smul, sub_neg_eq_add] using c.log_sub hu (-k)
  · intro u hu k
    change c.projectedLap x₀ _ = c.projectedLap x₀ u
    have eq : c.lap (u + k • c.unit) = c.lap u := by
      simpa only [neg_smul, sub_neg_eq_add] using c.lap_sub hu (-k)
    rw [projectedLap, projectedLap, eq]
  · intro u hu k
    change c.projectedRicci x₀ _ = c.projectedRicci x₀ u
    have eq : c.canonicalRicci (u + k • c.unit) = c.canonicalRicci u := by
      simpa only [neg_smul, sub_neg_eq_add] using c.ricci_sub hu (-k)
    rw [projectedRicci, projectedRicci, eq]
  · intro u hu k p
    simpa only [neg_smul, sub_neg_eq_add] using! inv u hu (-k) p

/-- From (7.1) to (5.1). Both pressures are in the Chen–Zheng sign. -/
def poissonChange :
    ChangeGauge ((c.poisson ν x₀ sol).evolution ι c.canonicalLog)
      ((c.exponentialPoisson ν x₀ sol).evolution ι c.canonicalLog) :=
  ChangeGauge.of_poisson _ _ _ _ ((c.ev x₀).comp ι) (c.ev_unit x₀)
    (c.regauge_translation ν x₀ sol (c.gauge ν) (fun _ hu => c.gauge_sub ν hu))
    (c.regauge_translation ν x₀ sol (c.exponentialGauge ν) (fun _ _ _ _ => rfl))
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Recover the unprojected Laplacian from the energy-gauge calculation:
the correction is spatially constant, including for rough initial data. -/
theorem exponential_pressure_iff (hu : u ∈ c.domain) (p : E) :
    (c.exponentialPoisson ν x₀ sol).pressure u = p ↔
      c.lap u p = c.canonicalRicci u - c.family.b.meanScalar ν • ι c.unit ∧
      (∫ x, Real.exp (c.ev x (ι p)) ∂c.family.b.probability ν) = 1 := by
  let := c.completeStrong
  let G := c.poisson ν x₀ sol
  let P := c.exponentialPoisson ν x₀ sol
  rw [← c.exponentialGauge_zero ν u]
  constructor
  · rintro rfl
    refine ⟨?_,congrArg Prod.snd (P.equation hu)⟩
    obtain ⟨k,h⟩ := (c.poissonChange ν x₀ sol).constants u hu
    change G.pressure u - P.pressure u = k • c.unit at h
    have eq := congrArg (c.lap u) h
    rw [map_sub, map_smul, c.lap_unit hu, smul_zero] at eq
    exact (sub_eq_zero.mp eq).symm.trans (c.pressure_lap ν x₀ sol hu)
  · rintro ⟨he,hg⟩
    apply (P.solvable hu).unique (P.equation hu)
    refine Prod.ext (sub_eq_zero.mpr ?_) hg
    change c.proj x₀ (c.lap u p) = c.proj x₀ (c.canonicalRicci u)
    rw [he, map_sub, proj, ConstantSplitting.projection_smul, sub_zero]

/-- The negative pressure variation has exponential mean zero, (5.7). -/
theorem exponential_variation_zero (hu : u ∈ c.domain) (v : E) :
    let P := c.exponentialPoisson ν x₀ sol
    (∫ x, c.ev x (ι (P.variation u v)) * Real.exp (c.ev x (ι (P.pressure u)))
      ∂c.family.b.probability ν) = 0 := by
  let := c.completeStrong
  let := c.completeWeak
  intro P
  exact P.variation_normalized (c.family.b.probability ν) hu v (c.scalar.comp ι)
    (V := 1) fun y hy => ((c.exponential_pressure_iff ν x₀ sol hy _).mp rfl).2

open scoped ComplexOrder Matrix.Norms.Operator

/-- Equation (3.6) at every point of every chart. -/
theorem exponential_pressure_at (hu : u ∈ c.domain) (s : Site a) :
    IsPressure (c.metric s u)
      (c.metricDirection s ((c.exponentialPoisson ν x₀ sol).pressure u))
      (c.family.b.chartRicci s.1 s.2) (c.family.b.meanScalar ν) := by
  let P := c.exponentialPoisson ν x₀ sol
  have h := ((c.exponential_pressure_iff ν x₀ sol hu (P.pressure u)).mp rfl).1
  rw [IsPressure, ← c.lap_chart hu, ← c.ricci_chart hu, h, map_sub, map_smul,
    c.ev_unit, smul_eq_mul, mul_one]

/-- In (5.6), both the direction and the pressure variation live in
the strong two-jet space, including at the initial slice. -/
theorem exponential_variation_at (hu : u ∈ c.domain) (v : E) (s : Site a) :
    let P := c.exponentialPoisson ν x₀ sol
    IsVariation (c.metric s u) (c.metricDirection s (P.pressure u))
      (c.family.b.chartRicci s.1 s.2) (c.metricDirection s v)
      (c.metricDirection s (P.variation u v)) := by
  let := c.completeStrong
  let := c.completeWeak
  intro P
  exact P.variation_equation hu v (c.metric s) (c.metricDirection s) (c.hasFDerivAt_metric s u)
    (isUnit_iff_ne_zero.mpr ((c.domain_iff u).mp hu s).det_pos.ne')
    (fun _ h => c.exponential_pressure_at ν x₀ sol h s)

/-- In (7.1) the subtracted scalar is the moving mean of the
exponential-gauge velocity. No smoothness at the initial time is needed. -/
theorem poissonChange_mean (hu : u ∈ c.domain) :
    (c.poissonChange ν x₀ sol).correction u =
      c.integralAt ν u (c.scalar (c.canonicalLog u -
        ι ((c.exponentialPoisson ν x₀ sol).pressure u))) := by
  let P := c.poisson ν x₀ sol
  let m := (c.integralAt ν u).comp c.scalar
  apply (c.poissonChange ν x₀ sol).energy hu m (c.mean_unit ν hu)
  change c.integralAt ν u (c.scalar (ι (P.pressure u))) =
    c.integralAt ν u (c.scalar (c.canonicalLog u))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← c.gauge_value ν hu]
  exact congrArg Prod.snd (P.equation hu)

/-- The same scalar from (3.7), with no choice of evaluation point
in the integral formula. -/
theorem poissonChange_log (hu : u ∈ c.domain) :
    (c.poissonChange ν x₀ sol).correction u =
      Real.log (∫ x, Real.exp (c.ev x (ι ((c.poisson ν x₀ sol).pressure u)))
        ∂c.family.b.probability ν) := by
  let ev := fun x => (c.ev x).comp ι
  have h := (c.poissonChange ν x₀ sol).exponential (c.family.b.probability ν) ev
    c.ev_unit hu one_pos (((c.exponential_pressure_iff ν x₀ sol hu _).mp rfl).2)
  rw [div_one] at h
  exact h

end PCF.Flow.CoverChart
