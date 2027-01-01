module

public import LCMA.CurveBand
public import LCMA.SmoothEstimates
import Kahler.Heat.HeatTrace
import Mathlib.Tactic.Positivity

/-! # Logarithmic integrability on a compact Kähler curve

Corollary 1.8(iv) and Remark 5.23, with the constant chosen before
the metric, source and normalized weak solution. The critical result
is individual continuity and makes no claim of a uniform modulus.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory LogBands LogBandEstimate LogModulus

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The constant in (1.11b) can be fixed before the actual metric. -/
def UniformCurveLog (b : a.Potential) : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ →
    (∀ m K : ℝ, 1 < m → 0 ≤ K → ∃ L : ℝ, 0 ≤ L ∧
      ∀ g : b.SameClass, g.val.Smooth →
        (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
        ∀ {u f : X → ℝ}, ChartSolution ν g u f →
          Integrable (fun x => |f x| * height f x ^ m) (b.probability ν) →
          (∫ x, |f x| * height f x ^ m ∂b.probability ν) ≤ K →
            LogRepresentative ν b u (m-1) L) ∧
    ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
      ∀ {u f : X → ℝ}, ChartSolution ν g u f →
        Integrable (fun x => |f x| * height f x) (b.probability ν) →
          ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u

variable {ν}

theorem MixedEstimates.curve_log {s : ModulusConstants} {Λ C m K : ℝ} {u f : X → ℝ}
    (e : MixedEstimates w ν g s Λ) (one : Fintype.card ι = 1)
    (shift : CurveShift ν b C) (hm : 1 < m) (hK : 0 ≤ K) (h : ChartSolution ν g u f)
    (int : Integrable (fun x => |f x| * height f x ^ m) (b.probability ν))
    (cap : (∫ x, |f x| * height f x ^ m ∂b.probability ν) ≤ K) :
    let A := coefficient (m-1) Λ (curveConstant C) K
    LogRepresentative ν b u (m-1) ((1+s.D)*A + (2+s.D)*A*s.α ^ (-(m-1))) := by
  have dim : 0 < Fintype.card ι := by rw [one]; decide
  have hyp := e.log_endpoint_of_band h dim (m := m) (by simpa only [one,ite_true] using hm)
    hK (curveConstant_pos C).le
  simp only [exponent,one,ite_true,Nat.cast_one,inv_one,Real.rpow_one] at hyp
  exact hyp fun t ht le B hb => shift.band_log e.toWeakEstimates
    (h.source_measurable w ν) ht le hb (zero_le_one.trans hm.le) int cap

theorem UniformWeakEstimates.curve_log [ConnectedSpace X] (e : UniformWeakEstimates b w ν)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (one : Fintype.card ι = 1)
    (heat : b.RiemannianHeat) (ref : b.RealHarnackAt) :
    UniformCurveLog ν b := by
  have dim : 0 < Fintype.card ι := by rw [one]; decide
  have solve := (heat.existence inferInstance dim hb.metricRegular).solvable w
  obtain ⟨C,_,shift⟩ := curve_shift w ν hd hb one solve ref
  intro l Λ hl le
  obtain ⟨s,est⟩ := e l Λ hl le
  constructor
  · intro m K hm hK
    let A := coefficient (m-1) Λ (curveConstant C) K
    have ha : 0 ≤ A := coefficient_nonneg (sub_pos.mpr hm) (hl.le.trans le)
      (curveConstant_pos C).le hK
    have hD := s.smoothing_nn
    have hα := s.pos
    refine ⟨(1+s.D)*A + (2+s.D)*A*s.α ^ (-(m-1)),by positivity,?_⟩
    intro g hg rho u f h int cap
    exact (est g hg rho).curve_log one shift hm hK h int cap
  · intro g hg rho u f h int
    have ev := est g hg rho
    exact ev.continuous_of_band_mass h (curveConstant_pos C).le int
      (fun _ ht small _ hB => shift.band_mass ev.toWeakEstimates
        (h.source_measurable w ν) ht small hB)

end LCMA
