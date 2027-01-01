module

public import Kahler.CoverProbability
public import Kahler.CoverLengthTrace

/-! # Local comparison of volumes and trace-weighted volumes

In the affine interpolation argument one integrates a determinant
inequality in the fixed reference probability. The trace term is
then read in its own metric, with no loss from a global density ratio.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {k g u : a.Potential} {φ ψ : X → ℝ} {t L : ℝ}
  {S : Set X} (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

private theorem integrable (k : a.Potential) {f : X → ℝ} (hf : Continuous f) :
    IntegrableOn f S (k.probability ν) :=
  (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn

theorem trace_integral_of_le (k g : a.Potential) (hs : MeasurableSet S)
    (h : ∀ x, Wedge.trace (k.frame g x).w ≤ L) :
    (∫ x in S, Wedge.trace (k.frame g x).w ∂g.probability ν) ≤
      L * (g.probability ν).real S := by
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (integrable ν _ (k.continuous_trace_frame g))
    (integrable_const _).integrableOn hs (fun x _ => h x)

include w

omit [Nonempty X] in
theorem Represents.setIntegral_ratio (h : k.Represents g φ) (hs : MeasurableSet S)
    (f : X → ℝ) :
    (∫ x in S, f x ∂g.probability ν) =
      ∫ x in S, f x * Real.exp (k.ratio g x) ∂k.probability ν := by
  rw [h.probability_ratio w ν, ← integral_indicator hs, integral_exp_density
    (k.continuous_ratio g), ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ S <;> simp [hx,mul_comm]

theorem Represents.local_volume_le (h : k.Represents g φ) (hs : MeasurableSet S)
    (step : ∀ x, Real.exp (k.ratio g x) ≤
      1 + t * Wedge.trace (u.frame g x).w * Real.exp (k.ratio g x)) :
    (g.probability ν).real S ≤ (k.probability ν).real S +
      t * ∫ x in S, Wedge.trace (u.frame g x).w ∂g.probability ν := by
  have tr := (u.continuous_trace_frame g).mul (k.continuous_ratio g).rexp
  rw [measureReal_exp_density (k.continuous_ratio g) (h.probability_ratio w ν) hs,
    h.setIntegral_ratio w ν hs,← integral_const_mul]
  have it : IntegrableOn (fun x => t * (Wedge.trace (u.frame g x).w *
      Real.exp (k.ratio g x))) S (k.probability ν) :=
    integrable ν k ((continuous_const (y := t)).mul tr)
  have mass : (k.probability ν).real S = ∫ _ in S, (1 : ℝ) ∂k.probability ν := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [mass,← integral_add (integrable_const _) it]
  exact setIntegral_mono_on (integrable ν k (k.continuous_ratio g).rexp)
    ((integrable_const _).add it) hs fun x _ => by simpa only [mul_assoc] using step x

theorem Represents.local_trace_le (h : k.Represents u φ) (h' : k.Represents g ψ)
    (hs : MeasurableSet S)
    (step : ∀ x, Wedge.trace (k.frame u x).w * Real.exp (k.ratio u x) ≤
      L * Real.exp (k.ratio g x)) :
    (∫ x in S, Wedge.trace (k.frame u x).w ∂u.probability ν) ≤ L * (g.probability ν).real S := by
  rw [h.setIntegral_ratio w ν hs,
    measureReal_exp_density (k.continuous_ratio g) (h'.probability_ratio w ν) hs,← integral_const_mul]
  exact setIntegral_mono_on
    (integrable ν k ((k.continuous_trace_frame u).mul (k.continuous_ratio u).rexp))
    (integrable ν k (continuous_const.mul (k.continuous_ratio g).rexp)) hs fun x _ => step x

theorem Represents.volume_compare (h : k.Represents u φ) (h' : k.Represents g ψ)
    (hs : MeasurableSet S)
    (step : ∀ x, Real.exp (k.ratio u x) ≤ L * Real.exp (k.ratio g x)) :
    (u.probability ν).real S ≤ L * (g.probability ν).real S := by
  rw [measureReal_exp_density (k.continuous_ratio u) (h.probability_ratio w ν) hs,
    measureReal_exp_density (k.continuous_ratio g) (h'.probability_ratio w ν) hs,← integral_const_mul]
  exact setIntegral_mono_on (integrable ν k (k.continuous_ratio u).rexp)
    (integrable ν k (continuous_const.mul (k.continuous_ratio g).rexp)) hs fun x _ => step x

end Kahler.ComplexCover.Potential
