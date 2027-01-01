module

public import PCF.Dissipation.DissDerivative
public import PCF.Equation.ScalarEvolution
public import PCF.Dissipation.VelocityEnergy
public import Kahler.RicciPairing
public import Kahler.FormGradientBound
public import Kahler.VelocityDefect
import Mathlib.Tactic.Linarith

/-! # Dirichlet dissipation on the actual positive-time flow

Chen–Zheng (8.1) follows by differentiating the scalar curvature and
using the closed form Ric + ∂∂̄v. The two error terms have coefficient
one for the Hilbert–Schmidt and absolute trace norms respectively.
-/
@[expose] public section
noncomputable section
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

open ComplexCover

include r in
theorem kinetic_variation (sol : c.model.Solution φ (Ici 0)) (ht : 0 < t) :
    let b := c.family.u (φ t)
    let v := c.model.flowSpeed (φ t)
    ∃ d, HasDerivAt (c.charts.diss ν (haar := haar) ∘ φ) d t ∧
      ∃ p : PCF.ParabolicTheory.Stability.Variation d (b.lichnerowiczEnergy ν v),
        |p.tensor| + |p.volume| ≤ b.hessianDefect v * c.charts.diss ν (haar := haar) (φ t) := by
  intro b v
  let z := r.velocityTest sol ht
  have hv := Test4.twice z
  have reg : b.RegularLogVolume :=
    b.regularLogVolume_of_six fun i => ((c.smoothGeometry.background.of_represents
      (c.family.represents (φ t)) (c.smoothGeometry.smooth (φ t))) i).of_le (by simp)
  have eq (x : X) : b.formTrace (Form.ricci b) x + b.laplacian z.val x = c.model.Rbar := by
    rw [b.formTrace_ricci]
    have s := c.charts.scalar_intrinsic (φ t) x
    have l := c.charts.lapSpeed_scalar (φ t) x
    exact (congrArg₂ (· + ·) s.symm l).trans (add_sub_cancel _ _)
  let q := fun s => (c.family.u (φ s)).laplacian (c.model.flowSpeed (φ s))
  have reduced := b.poisson_ricci_variation a.cutoffs ν z reg eq
    (s := TimeIntegral.speed q t) (r.scalarEvolution sol ht)
  have derivative := r.diss_deriv sol ht
  let R := ∫ x, b.formGradient (Form.ricci b) z.val x ∂b.probability ν
  let H₂ := ∫ x, b.formGradient (Form.testHess z) z.val x ∂b.probability ν
  let V := ∫ x, b.laplacian z.val x * b.gradEnergy z.val x ∂b.probability ν
  let L := ∫ x, (b.laplacian z.val x)^2 ∂b.probability ν
  have comm : L = b.lichnerowiczEnergy ν v + R :=
    (sub_eq_iff_eq_add.mp (b.lichnerowicz_formula a.cutoffs ν z).symm)
  refine ⟨_, derivative,
    { mixed := L, ricci := R, tensor := -H₂, pressure := R + H₂, volume := V
      harmonic := by rw [sub_neg_eq_add]
      commutation := comm
      evolution := reduced.trans ?_ }, ?_⟩
  · change -2 * b.lichnerowiczEnergy ν v + H₂ + V =
      -H₂ - R - b.lichnerowiczEnergy ν v - L + 2 * (R + H₂) + V
    linarith only [comm]
  · change |-H₂| + |V| ≤ (b.hessianSize z.val + b.traceSize z.val) * b.dirichlet ν z.val
    rw [abs_neg, add_mul]
    exact add_le_add
      (b.integral_formGradient_abs_le ν (Form.testHess z) hv (b.hessianSize_bound hv))
      (b.integral_mul_gradEnergy_abs_le ν hv (b.continuous_laplacian hv) (b.traceSize_bound hv))

end PCF.Flow.CoverModel.Analysis
