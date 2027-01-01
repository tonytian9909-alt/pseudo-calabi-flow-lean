module

public import PCF.Equation.JointVelocity
public import Kahler.MovingDirichlet

/-! # Positive-time variation of the normalized velocity dissipation

The PCF metric velocity is the complex Hessian of the test itself.
Consequently the logarithmic volume derivative equals its Laplacian.
No choice of representative or derivative of a time-dependent group
action enters the calculation.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.Analysis
open Kahler MeasureTheory Set TimeIntegral

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} (r : c.Analysis)
  {φ : ℝ → H} {t : ℝ}

include r in
theorem diss_deriv (sol : c.model.Solution φ (Ici 0)) (ht : 0 < t) :
    let g := fun s => c.family.u (φ s)
    let v := fun s => c.model.flowSpeed (φ s)
    let q := fun s => (g s).laplacian (v s)
    HasDerivAt (c.charts.diss ν (haar := haar) ∘ φ)
      (-(∫ x, 2 * v t x * speed q t x + v t x * (g t).hessianPair (v t) (v t) x +
        v t x * (q t x)^2 ∂(g t).probability ν)) t := by
  intro g v q
  have reg := c.joint φ _ sol.1
  rw [interior_Ici] at reg
  have d := ComplexCover.Potential.moving_dirichlet_deriv a.cutoffs ν
    (b := c.family.b) (g := g) (φ := fun s => c.family.φ (φ s)) (v := v t) (f := v)
    isOpen_Ioi (fun s _ => c.family.represents (φ s)) reg ht
    (fun _ _ hy => c.metric_deriv sol ht hy)
    (fun i => (r.global_velocity sol i).of_le (by simp))
  simp only [pow_two,mul_assoc] at d ⊢
  exact d

end PCF.Flow.CoverModel.Analysis
