module

public import Kahler.NormalizedProduct
public import Kahler.MetricHomothety
public import Kahler.WedgeProbability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-! # Moving one slot of a mixed intersection to a normalized background

The moving form is unchanged. Only the background slots are rescaled.
Compare the two determinant pencils before taking the derivative, so
the change in the denominator cancels exactly against the top power.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section Pencil
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {b k : a.Potential} {c : ℝ}

theorem mixedCoefficient_of_scaled_metric
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y)
    (u : a.Potential) (x : X) :
    k.mixedCoefficient u 1 x = b.mixedCoefficient u c x / c ^ Fintype.card ι := by
  have pencil (t : ℝ) :
      k.detRatio (fun i y => ((1 : ℝ) : ℂ) • k.metric i y + t • u.metric i y) x =
      b.detRatio (fun i y => (c : ℂ) • b.metric i y + t • u.metric i y) x /
        c ^ Fintype.card ι := by
    rw [detRatio, detRatio, eq _ _ (a.point_mem x), Complex.ofReal_one, one_smul,
      Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      div_mul_eq_div_div_swap]
  unfold mixedCoefficient
  simp_rw [pencil]
  rw [deriv_div_const, div_right_comm]

end Pencil

variable [Fintype κ] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X} (b : a.Potential)

/-- The measure ωⁿ / V_ω uses the genuine exterior power. -/
theorem normalized_wedge :
    (a.wedgeMeasure b.metric univ univ)⁻¹ • a.wedgeMeasure b.metric univ =
      b.riemannianProbability := by
  rw [b.wedgeMeasure_eq_topPower, topPower, riemannianProbability, ProbabilityTheory.cond,
    Measure.restrict_univ, normalize_smul _ (by positivity) (by simp)]

theorem unitWedge_topPower (hn : 0 < Fintype.card ι) :
    b.unitWedge.topPower = b.riemannianProbability := by
  rw [← b.unitWedge.wedgeMeasure_eq_topPower, b.unitWedge_probability MeasureTheory.volume hn,
    b.probability_eq_riemannian]

theorem unitWedge_topMass (hn : 0 < Fintype.card ι) :
    b.unitWedge.topMass = 1 := by
  rw [topMass, b.unitWedge_topPower hn, probReal_univ]

theorem unitWedge_mass (hn : 0 < Fintype.card ι) :
    a.wedgeMeasure b.unitWedge.metric univ univ = 1 := by
  rw [b.unitWedge.wedge_mass, b.unitWedge_topMass hn, ENNReal.ofReal_one]

/-- Positive homotheties scale the entire measure, before integration. -/
theorem topPower_of_scaled_metric {k : a.Potential} {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.topPower = ENNReal.ofReal (c ^ Fintype.card ι) • b.topPower := by
  obtain ⟨_,_,_,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  rw [← k.wedgeMeasure_eq_topPower, ← b.wedgeMeasure_eq_topPower, scale.metric, scale.metric,
    volume_scale_metric MeasureTheory.volume hc eq]
  exact smul_comm _ _ _

/-- A mixed integral evaluated on the rescaled Kähler metric is the
coefficient obtained by inserting the same scale in the original pencil. -/
theorem mixedIntegral_of_scaled_metric {k : a.Potential} {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y)
    (u : a.Potential) : k.mixedIntegral u 1 = b.mixedIntegral u c := by
  rw [mixedIntegral, b.topPower_of_scaled_metric hc eq, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  simp_rw [mixedCoefficient_of_scaled_metric eq u]
  rw [integral_div, mul_div_cancel₀ _ (pow_ne_zero _ hc.ne'), mixedIntegral]

theorem unitWedge_mixedIntegral (u : a.Potential) :
    b.unitWedge.mixedIntegral u 1 = b.mixedIntegral u b.unitScale :=
  b.mixedIntegral_of_scaled_metric b.unitScale_pos (b.rescale_metric b.unitScale_pos) u

end Kahler.ComplexCover.Potential
