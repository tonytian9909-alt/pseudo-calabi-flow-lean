module

public import Kahler.RelativeDensity
public import Kahler.RiemannianAverage
public import Kahler.NormalizedMetric
import Kahler.CoverKernel
import Kahler.CoverJacobianBound
import Kahler.CofactorFrame

/-! # Comparison for the unshifted complex Monge–Ampère equation

The logarithmic determinant lies below its supporting trace. A one-sided
ordering of log densities on the same compact class therefore forces the
difference of potentials to be constant. No uniform Poincaré estimate,
choice of energy level or auxiliary equation is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section Pointwise
variable [TopologicalSpace X] {a : ComplexCover ι κ X}
  {b u : a.Potential} {φ : X → ℝ}

/-- Tangent line inequality for the log volume, with the Laplacian
taken at the initial metric. -/
theorem Represents.ratio_le_laplacian (p : b.Represents u φ) (x : X) :
    b.ratio u x ≤ b.laplacian φ x := by
  let s := b.frame u x
  have prod : (∏ i, s.a i) = Real.exp (b.ratio u x) := by
    have e := s.density_prod.symm.trans s.density_exp
    change _ = Real.exp ((b.frame u x).F 0).re at e
    rwa [b.F_eq u x, Complex.ofReal_re] at e
  have eq := congrArg Real.log prod
  rw [Real.log_prod (fun i _ => (s.pos i).ne'),Real.log_exp] at eq
  rw [p.laplacian_along,b.frame_T_self,u.frame_T_swap,← eq]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,mul_one,Wedge.trace] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (s.pos i)))

end Pointwise

variable [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [ConnectedSpace X] {a : ComplexCover ι κ X}
  {b u v : a.Potential} {φ ψ : X → ℝ}

/-- On a closed connected background a subharmonic test is constant. -/
theorem constant_of_laplacian_nonneg (b : a.Potential) (h : a.Twice φ)
    (nn : ∀ x, 0 ≤ b.laplacian φ x) (x y : X) : φ x = φ y := by
  have c := b.continuous_laplacian h
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (b.mean_lap a.cutoffs MeasureTheory.volume h)
  exact b.constant_of_laplacian_eq_zero MeasureTheory.volume h
    (congrFun ((c.ae_eq_iff_eq _ continuous_zero).mp ae)) x y

/-- Ordering in either direction suffices. The additive constant is
recovered by evaluation at any point, before choosing a normalization. -/
theorem Represents.sub_const_of_ratio_le (p : b.Represents u φ) (r : b.Represents v ψ)
    (le : b.ratio u ≤ b.ratio v) (x y : X) : ψ x - φ x = ψ y - φ y := by
  have d := p.diff r
  refine u.constant_of_laplacian_nonneg d.twice (fun z => ?_) x y
  apply le_trans _ (d.ratio_le_laplacian z)
  have h := le z
  rwa [b.ratio_add u v z,le_add_iff_nonneg_right] at h

/-- Means may be taken against any fixed probability, including the
background probability in the Chen–He estimate. -/
theorem Represents.eq_of_ratio_le_of_mean (p : b.Represents u φ) (r : b.Represents v ψ)
    (le : b.ratio u ≤ b.ratio v) {μ : Measure X} [IsProbabilityMeasure μ]
    (same : (∫ x, φ x ∂μ) = ∫ x, ψ x ∂μ) : φ = ψ := by
  funext x
  have e : ψ - φ = fun _ => ψ x - φ x :=
    funext fun y => p.sub_const_of_ratio_le r le y x
  have h := integral_sub (μ := μ)
    ((a.continuous_test r.twice).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((a.continuous_test p.twice).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∫ y, (ψ - φ) y ∂μ) = _ at h
  rw [e,integral_const,probReal_univ,one_smul,same,sub_self] at h
  exact (sub_eq_zero.mp h).symm

theorem eq_of_relativeDensity_le_of_mean (hp : b.admissible φ) (hr : b.admissible ψ)
    (le : b.relativeDensity φ ≤ b.relativeDensity ψ)
    (same : (∫ x, φ x ∂b.riemannianVolume) = ∫ x, ψ x ∂b.riemannianVolume) : φ = ψ := by
  obtain ⟨u,p⟩ := hp
  obtain ⟨v,r⟩ := hr
  rw [p.relativeDensity_eq_ratio,r.relativeDensity_eq_ratio] at le
  apply p.eq_of_ratio_le_of_mean r le (μ := b.riemannianProbability)
  rw [b.integral_riemannianProbability,b.integral_riemannianProbability,same]

end Kahler.ComplexCover.Potential
