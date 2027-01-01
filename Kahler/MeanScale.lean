module

public import Kahler.PeakSubmean
public import Kahler.PeakPoincare
public import Kahler.RicciBalls
public import Kahler.ChartLinked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two independent static ingredients for the local peak construction

The mean-value problem uses only the metric and its own measure. It
does not mention minimizers. The extremal problem uses a single
coordinate domain and makes no curvature assumption on Ricci.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Metric

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- The minimizer from Claim 3.2 together with the real-slope form
of Lemma 3.6. ChartVariation derives this from attainment and the
quotient approximation (3.24). Here l is the inverse length scale
and c is the reciprocal of c₀. -/
def MinimumPoincare (a : ComplexCover ι κ X) (ν : Measure (ι → ℂ)) : Prop :=
  0 < Fintype.card ι → ∀ k : a.Potential, k.Smooth →
    ∀ (i : κ) (z : ι → ℂ) (R : ℝ), 0 < R → closedBall z R ⊆ (a.e i).source →
    ∀ q ∈ a.e i '' ball z R, ∀ c l : ℝ, 0 < c → 0 < l →
    ∀ β : ℝ, 0 < β → β ≤ 1/2 →
    let μ := (ν.restrict (ball z R)).map (a.e i)
    let φ x := c*l^2 * k.v i ((a.e i).symm x)
    ∃ h, WeightedMinimum μ φ q (a.holomorphicClass i (ball z R)) 0 β h ∧
      SlopePoincare (weightMeasure μ (extremalDensity μ φ q 0 β h))
        (fun x y => l * k.chartDistance x y) (3 * (1/c)/2)

variable [Fintype κ] [CompactSpace X]

/-- Local mean-value inequality proved in MeanValue. The integration mass
on both sides is measured by the same probability. The double ball
provides room for the local test and its derivatives. -/
def LocalLogMean (a : ComplexCover ι κ X) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ConnectedSpace X → 0 < Fintype.card ι → ∀ C c : ℝ, 0 < C → 0 < c →
    ∃ M : ℝ, 0 < M ∧ ∀ k : a.Potential, k.Smooth →
    ∀ K l : ℝ, 0 < K → k.RicciLower K → 0 < l → K ≤ C*l^2 →
    ∀ (y : X) (U : Set X), IsOpen U → {x | l * k.chartDistance y x < 2} ⊆ U →
    let s := {x | l * k.chartDistance y x < 1}
    k.LogSubmean (k.probability ν) U s y (c*l^2) ((k.probability ν).real s) M

/-- Refining a fixed spatial metric does not rescale its probability
measure. Both the test potential and the curvature coefficient scale
by 2^j. -/
theorem scale_id {r : ℝ} (hr : 0 < r) (j : ℕ) (c : ℝ) :
    c * (Real.sqrt 2 ^ j / Real.sqrt r)^2 = 2^j * (c/r) := by
  rw [div_pow,← pow_mul,mul_comm j,pow_mul,Real.sq_sqrt zero_le_two,Real.sq_sqrt hr.le]
  ring


variable {ν : Measure (ι → ℂ)} {k : a.Potential} {i : κ} {z : ι → ℂ}
  {R r C c : ℝ} {q : X}

omit [Fintype κ] [CompactSpace X] [BorelSpace X] in
theorem MinimumPoincare.dyadic (ext : a.MinimumPoincare ν)
    (hn : 0 < Fintype.card ι) (smooth : k.Smooth)
    (hR : 0 < R) (sub : closedBall z R ⊆ (a.e i).source) (hq : q ∈ a.e i '' ball z R)
    (hc : 0 < c) (hr : 0 < r) (j : ℕ) (β : ℝ) (hb : 0 < β) (hi : β ≤ 1/2) :
    let μ := (ν.restrict (ball z R)).map (a.e i)
    let φ x := c/r * k.v i ((a.e i).symm x)
    ∃ h, WeightedMinimum μ φ q (a.holomorphicClass i (ball z R)) j β h ∧
      SlopePoincare (weightMeasure μ (extremalDensity μ φ q j β h))
        (dyadicDistance (fun x y => k.chartDistance x y / Real.sqrt r) j) (3 * (1/c)/2) := by
  let l := Real.sqrt 2 ^ j / Real.sqrt r
  have aux := ext hn k smooth i z R hR sub q hq c l hc (by unfold l; positivity) β hb hi
  let φ x := c/r * k.v i ((a.e i).symm x)
  let ψ x := c*l^2 * k.v i ((a.e i).symm x)
  have weights : scaledWeight ψ q 0 β = scaledWeight φ q j β := by
    funext g x
    dsimp only [ψ,φ,l,scaledWeight,peakWeight]
    rw [scale_id hr,pow_zero,one_mul,mul_sub,mul_assoc,mul_assoc]
  have dist : (fun x y => l * k.chartDistance x y) =
      dyadicDistance (fun x y => k.chartDistance x y / Real.sqrt r) j := by
    funext x y
    unfold l dyadicDistance
    ring

  obtain ⟨h,min,pi⟩ := aux
  refine ⟨h,⟨min.mem,min.value,?_,?_⟩,?_⟩
  · dsimp only [extremalMass]
    rw [← weights]
    exact min.pos
  · intro g hg val int
    change Integrable (scaledWeight φ q j β g) _ at int
    rw [← weights] at int
    dsimp only [extremalMass]
    rw [← weights]
    exact min.least g hg val int
  · unfold extremalDensity extremalMass
    rw [← weights,← dist]
    exact pi

end Kahler.ComplexCover
