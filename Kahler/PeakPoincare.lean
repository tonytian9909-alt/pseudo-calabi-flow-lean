module

public import Kahler.ExtremalPeak
public import Kahler.WeightedProbability
public import Kahler.SlopeConcentration
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # From weighted Poincaré and mean-value estimates to a peak family

Each exponent can have many minimizers. Both tests at a given exponent
and scale must concern the very same minimizer. No comparison of distinct
minimizers or compatibility of choices is assumed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ProbabilityTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ ν : Measure X}
  {w f φ : X → ℝ} {d : X → X → ℝ} {D M : ℝ} {q : X} {U : Set X} {S : Set (X → ℂ)}

/-- The three inputs correspond to Claim 3.2, the real-slope application
of Lemma 3.6, and Claim 3.17. -/
def PeakTests (μ ν : Measure X) (d : X → X → ℝ) (φ : X → ℝ)
    (q : X) (U : Set X) (S : Set (X → ℂ)) (D M : ℝ) : Prop :=
  ∀ (j : ℕ) (b : ℝ), 0 < b → b ≤ 1/2 → ∃ h : X → ℂ,
    WeightedMinimum μ φ q S j b h ∧
    let w := extremalDensity μ φ q j b h
    SlopePoincare (weightMeasure μ w) (dyadicDistance d j) (3*(1/(2*D^2))/2) ∧
    ∀ y ∈ U, dyadicVolume ν d j y * w y ≤ M * ∫ x in {x | dyadicDistance d j y x < 1}, w x ∂μ

variable [CompactSpace X] [BorelSpace X]

/-- The mean is taken with respect to the normalized extremal density.
No uniform bound on the diameter enters the argument. -/
theorem SlopePoincare.moments
    (pi : SlopePoincare (weightMeasure μ w) d (3*(1/(2*D^2))/2))
    (hd : 0 < D) (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (one : (∫ x, w x ∂μ) = 1)
    (cf : Continuous f) (nf : ∀ x, 0 ≤ f x) (lip : ∀ x y, |f y - f x| ≤ d x y) :
    PeakMoments μ w f D (∫ x, f x ∂weightMeasure μ w) := by
  let _ := weightMeasure_probability hw hi one
  let m := ∫ x, f x ∂weightMeasure μ w
  have cz : Continuous (fun x => f x - m) := cf.sub continuous_const
  have zero : (∫ x, f x - m ∂weightMeasure μ w) = 0 := by
    rw [integral_sub (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have lips (x y) : |(f y - m) - (f x - m)| ≤ d x y := by
    rw [sub_sub_sub_cancel_right]
    exact lip x y
  have sm : 1/(2*D^2)*D^2 ≤ 1/2 := by field_simp; exact le_rfl
  have bound (t : ℝ) (ht : |t| = D) :
      ExponentialMoment μ w (fun x => t*(f x - m)) (1/2) := by
    have est := pi.concentration cz lips zero (by positivity) sm ht.le
    have c : Continuous (fun x => Real.exp (t*(f x-m))) := (continuous_const.mul cz).rexp
    obtain ⟨int,eq⟩ := weightMeasure_transfer hw hi c.measurable
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [← sq_abs t,ht] at est
    exact ⟨int,eq.trans_le (est.trans (Real.exp_le_exp.mpr sm))⟩
  exact ⟨integral_nonneg nf,bound D (abs_of_pos hd),bound (-D) (by rw [abs_neg,abs_of_pos hd])⟩

theorem PeakTests.family (t : PeakTests μ ν d φ q U S D M) (hd : 0 < D)
    (cf : Continuous (d q)) (nf : ∀ x, 0 ≤ d q x)
    (lip : ∀ x y, |d q y - d q x| ≤ d x y) :
    ∃ u, PeakFamily μ ν d φ q U S D M u := by
  unfold PeakTests at t
  choose! u min est using t
  refine ⟨u,min,?_,fun j b hb h y hy => (est j b hb h).2 y hy⟩
  intro j b hb h
  obtain ⟨nn,int,one,_⟩ := (min j b hb h).normalized
  refine ⟨_,(est j b hb h).1.moments hd nn int one (continuous_const.mul cf)
    (fun x => mul_nonneg (by positivity) (nf x)) ?_⟩
  intro x y
  simp only [dyadicDistance,← mul_sub,abs_mul,abs_of_nonneg
    (show 0 ≤ Real.sqrt 2 ^ j by positivity)]
  exact mul_le_mul_of_nonneg_left (lip x y) (by positivity)

end Kahler
