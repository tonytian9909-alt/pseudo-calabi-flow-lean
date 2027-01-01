module

public import Kahler.CofactorFrame
public import Kahler.Density
public import PCF.W1pEstimate.Static.Comparison
public import PCF.W1pEstimate.Static.TracePotential

/-! # Corollary 4.2 with a single choice of local potentials

The comparison and the inverse-trace estimate use the same moving measure and
gradient. No diagonalization in a neighborhood, derivative of an eigenvalue
or identification of two independently specified gradients is needed.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open Kahler Trace MeasureTheory
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} (s : NormalPair (Fin n) E)

def densityAt := (s.F s.x).re

def fixedGradientAt :=
  Real.sqrt (∑ i, ‖ScalarHessian.grad s.X s.Y s.F s.x i‖^2)

/-- The background eigenvalues are all one. Both gradient lengths are computed
from the same covector ∂F. -/
def Frame.of_potential : Frame n (densityAt s) (traceAt s) (fixedGradientAt s) (gradientAt s) where
  a := s.a
  b i := ‖ScalarHessian.grad s.X s.Y s.F s.x i‖^2
  pos := s.pos
  nonneg _ := sq_nonneg _
  volume := s.density_prod.symm.trans s.density_exp
  trace := by rw [traceAt, s.value, Complex.ofReal_re]; rfl
  fixed := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  moving := by
    have hw (i : Fin n) : 0 ≤ s.w i := (inv_pos.mpr (s.pos i)).le
    dsimp only [gradientAt]
    rw [Real.sq_sqrt (Wedge.metric_nonneg hw _)]
    simp only [Wedge.metric, NormalPair.w, real_inner_self_eq_norm_sq, div_eq_inv_mul]

variable [MetricSpace X] [MeasurableSpace X] {ν μ : Measure X}
  {p A B V K : ℝ} (a : X → NormalPair (Fin n) E)

/-- Geometric inputs on a slice. K is the negative bisectional curvature bound.
The moving volume has log density F relative to the fixed measure ν. -/
structure MetricSlice (ν μ : Measure X) (p A K : ℝ) (a : X → NormalPair (Fin n) E) : Prop where
  bounded : ∀ x, |((a x).phi (a x).x).re| ≤ A
  curvature : ∀ x i j, -K ≤ (a x).R i j
  cf : Continuous fun x => densityAt (a x)
  cg : Continuous fun x => gradientAt (a x)
  cg₀ : Continuous fun x => fixedGradientAt (a x)
  change : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (densityAt (a x))))
  tests : FrameTests μ p (traceLambda n K) (fun x => weightAt (a x) p (traceLambda n K))
    (fun x => traceAt (a x)) (fun x => frame (a x) p (traceLambda n K))

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]

/-- From a bound on a single moment of the moving gradient to the full
background Sobolev bound. In particular, the constants are independent of a. -/
theorem MetricSlice.compare {q Z : ℝ} (hp : 1 < p) (hk : 0 ≤ K) (hn : 0 < n) (hv : 0 < V)
    (hq : 0 < q) (h₁ : q ≤ p+1) (h₂ : (↑(n-1) : ℝ)*q ≤ p+1)
    (hB : 0 ≤ B) (hf : ∀ x, |densityAt (a x)| ≤ B)
    (d : MetricSlice ν μ p A K a) (vol : μ.real Set.univ ≤ V)
    (hz : moment μ (2*(p+1)) (fun x => gradientAt (a x)) ≤ Z) :
    let b := parameters hp hk hn hv A B
    sobolev ν q (fun x => densityAt (a x)) (fun x => fixedGradientAt (a x)) ≤
      b.sobolevCost (ν.real Set.univ) B q Z := by
  intro b
  let _ := finite_exp_density d.cf d.change
  have bound := from_potentials p a hp hk hn hv d.bounded hf d.curvature vol d.cg d.tests
  refine compare_of_moment b hq h₁ h₂ hB hf d.cf d.tests.ct d.cg d.cg₀ ?_
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun x => Frame.of_potential (a x)) ?_ vol le_rfl bound hz
  · intro x
    rw [← (Frame.of_potential (a x)).trace]
    exact Finset.sum_nonneg (fun i _ => (inv_pos.mpr ((a x).pos i)).le)
  · intro f _
    rw [d.change]
    exact integral_exp_density_inv d.cf f

end PCF.ContinuationEstimates.Static
