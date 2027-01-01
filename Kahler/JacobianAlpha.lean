module

public import Kahler.CoverAlpha
public import Kahler.CoverJacobianBound
public import Kahler.AlphaSup
import Mathlib.Tactic.Abel

/-! # Supremum of the logarithmic Jacobian corrected by a potential

The Ricci inequalities before taking a trace give semipositivity for
the corrected logarithmic density. Thus the same background alpha
invariant already used for potentials bounds this quantity as well.
The estimate requires no scalar Green kernel or metric comparison.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ} {A B : ℝ}

/-- The two constants can differ. The moving upper Ricci bound sets
the coefficient of the potential, and their sum sets the background. -/
theorem Represents.jacobian_form (h : b.Represents u φ) (A B : ℝ)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    a.testForm (fun j z => ((↑(A+B) : ℂ) • b.metric j z))
        (fun x => b.ratio u x + A * φ x) i y =
      (b.chartRicci i y + (B : ℂ) • b.metric i y) +
        ((A : ℂ) • u.metric i y - u.chartRicci i y) := by
  have openSet := (a.e i).open_source.mem_nhds hy
  have lin := gram_real_linear X Y 1 A
    ((smooth_complexify (b.smooth_ratio u i)).contDiffAt openSet)
    ((smooth_complexify (h.twice i)).contDiffAt openSet)
  simp only [one_mul, one_smul] at lin
  rw [testForm, show (fun x => b.ratio u x + A * φ x) ∘ a.e i =
    (fun z => (b.ratio u ∘ a.e i) z + A * (φ ∘ a.e i) z) from rfl, lin,
    gram_congr X Y (b.ratio_germ u hy), gram_sub X Y (u.smooth_logDet hy) (b.smooth_logDet hy),
    h.gram hy]
  unfold chartRicci
  simp only [Complex.coe_smul, add_smul, smul_sub]
  abel

theorem Represents.jacobian_upperTest (h : b.Represents u φ)
    (lower : ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (B : ℂ) • b.metric i y).PosSemidef)
    (upper : ∀ i y, y ∈ (a.e i).source →
      ((A : ℂ) • u.metric i y - u.chartRicci i y).PosSemidef) :
    a.UpperTest (fun j z => (↑(A+B) : ℂ) • b.metric j z) (fun x => b.ratio u x + A * φ x) := by
  have reg : a.Twice (fun x => b.ratio u x + A * φ x) :=
    fun i => (b.smooth_ratio u i).add (contDiffOn_const.mul (h.twice i))
  apply reg.upperTest
  intro i y hy
  rw [h.jacobian_form A B hy]
  exact (lower i y hy).add (upper i y hy)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]

/-- One upper bound for every pullback in every complex dimension.
The alpha invariant is applied to the background scaled by 2A. -/
theorem jacobian_upper (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (pos : 0 < A)
    (lower : ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (A : ℂ) • b.metric i y).PosSemidef)
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) (a.UpperTest b.metric)) :
    ∃ L : ℝ, ∀ (u : a.Potential) (φ : M → ℝ), b.Represents u φ →
      (∀ i y, y ∈ (a.e i).source → ((A : ℂ) • u.metric i y - u.chartRicci i y).PosSemidef) →
      ∀ x, b.ratio u x + A * φ x ≤ (∫ y, b.ratio u y + A * φ y ∂b.probability ν) + L := by
  have scaled := alpha.compare (θ := fun j z => (↑(A+A) : ℂ) • b.metric j z)
    (add_pos pos pos) (fun _ _ _ => by rw [sub_self]; exact Matrix.PosSemidef.zero)
  obtain ⟨L,_,bound⟩ := scaled.sup_of_sub_const (fun _ h => h.sub_const)
  refine ⟨L, fun u φ h up => bound _ (h.jacobian_upperTest lower up) ?_⟩
  exact (b.continuous_ratio u).add (continuous_const.mul (a.continuous_test h.twice))

end Kahler.ComplexCover.Potential
