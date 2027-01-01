module

public import Kahler.MixedGradient
public import PCF.W1pEstimate.Static.PressurePotential
import Mathlib.Tactic.Ring

/-! # Mixed contractions in the pressure estimate

In a moving normal frame (4.137) has three flux terms. The derivative
of log W is included in M₂. Its cost Θ is zero for Z = P, and depends
only on the gradient of the approximation for Z = P − a.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler ComplexHessian ScalarHessian

/-- G = |∂U|², H = |∂∂̄P|². The trace of ∂∂̄P contributes the dimension. -/
structure MixedBounds (n : ℕ) (Θ Q G R H F₂ M₁ M₂ M₃ : ℝ) : Prop where
  along : M₁^2 ≤ Q^2 * G * F₂
  weight : M₂^2 ≤ 4 * Θ * Q^2 * R * F₂
  hessian : M₃^2 ≤ 2 * (n+1 : ℝ) * H * Q * F₂

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {P a : E → ℂ}

def mixedAlong (P U F : E → ℂ) :=
  MixedGradient.pair (MixedGradient.mixed (s.gradientTensor P s.x))
    (grad s.X s.Y U s.x) (grad s.X s.Y F s.x)

def mixedHessian (P F : E → ℂ) :=
  MixedGradient.pair (MixedGradient.mixed (gram s.X s.Y P s.x))
    (grad s.X s.Y P s.x) (grad s.X s.Y F s.x)

def mixedTrace (P F : E → ℂ) :=
  (MixedGradient.mixed (s.gradientTensor P s.x) * gram s.X s.Y F s.x).trace.re

theorem mixedTrace_eq (P F : E → ℂ) :
    mixedTrace s P F = (s.normSq P s.x).re * s.normalLap F -
      s.contract P (gram s.X s.Y F s.x) := by
  have ht : (s.gradientTensor P s.x).trace = ((s.normSq P s.x).re : ℂ) := by
    rw [s.normSq_re]
    exact MixedGradient.trace_tensor (grad s.X s.Y P s.x)
  rw [mixedTrace, MixedGradient.mixed, ht, Matrix.sub_mul, Matrix.smul_mul, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
    s.normalLap_eq]
  rfl

/-- Split off the scalar Laplacian before applying Green's formula. -/
theorem remainderAt_eq (P : E → ℂ) :
    remainderAt s P = 2 * s.normalPairing P (s.complexLap P)
      - (s.normSq P s.x).re * s.normalLap s.reverseLogDensity
      + mixedTrace s P s.reverseLogDensity := by
  rw [remainderAt, mixedTrace_eq]
  ring

private theorem mass_eq (V : E → ℂ) :
    MixedGradient.mass (grad s.X s.Y V s.x) = (s.normSq V s.x).re :=
  (s.normSq_re V).symm

theorem mixedAlong_sq (P U F : E → ℂ) :
    mixedAlong s P U F ^ 2 ≤ (s.normSq P s.x).re^2 * (s.normSq U s.x).re *
      (s.normSq F s.x).re := by
  rw [← mass_eq, ← mass_eq, ← mass_eq]
  exact MixedGradient.pair_tensor_sq _ _ _

theorem mixedAlong_self (P F : E → ℂ) : mixedAlong s P P F = 0 :=
  MixedGradient.pair_self (grad s.X s.Y P s.x) _

theorem mixedAlong_sub (hp : DifferentiableAt ℝ P s.x) (ha : DifferentiableAt ℝ a s.x)
    (F : E → ℂ) : mixedAlong s P (P-a) F = -mixedAlong s P a F := by
  have hz : grad s.X s.Y (P-a) s.x = grad s.X s.Y P s.x - grad s.X s.Y a s.x := by
    exact funext (s.component_sub hp ha)
  unfold mixedAlong
  rw [hz]
  exact MixedGradient.pair_sub _ _ _

theorem mixedHessian_sq (hp : ContDiffAt ℝ 2 P s.x) (F : E → ℂ) :
    mixedHessian s P F ^ 2 ≤ 2 * (Fintype.card ι+1 : ℝ) * s.mixedEnergy P *
      (s.normSq P s.x).re * (s.normSq F s.x).re := by
  rw [s.mixedEnergy_eq hp, ← mass_eq, ← mass_eq]
  exact MixedGradient.pair_mixed_sq (gram s.X s.Y P s.x) _ _

variable {K S M R : ℝ}

/-- For a mollifier M = (C₁/r)². -/
theorem MixedBounds.near (hp : ContDiffAt ℝ 2 P s.x) (ha : DifferentiableAt ℝ a s.x)
    (U F : E → ℂ) (hs : |((P-a) s.x).re| ≤ S)
    (hm : (s.normSq a s.x).re ≤ M*R) :
    MixedBounds (Fintype.card ι) (K^2*S^2*M) (s.normSq P s.x).re
      (s.normSq U s.x).re R (s.mixedEnergy P) (s.normSq F s.x).re
      (mixedAlong s P U F) (2*K*((P-a) s.x).re * mixedAlong s P (P-a) F)
      (mixedHessian s P F) := by
  refine ⟨mixedAlong_sq s P U F, ?_, mixedHessian_sq s hp F⟩
  rw [mixedAlong_sub s (hp.differentiableAt (by norm_num)) ha, mul_pow, neg_sq]
  have hf := s.normSq_nonneg F
  have hz := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hz
  have ht := (mixedAlong_sq s P a F).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hf)
  rw [mul_pow (2*K)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) ht
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem MixedBounds.bounded (hp : ContDiffAt ℝ 2 P s.x) (U F : E → ℂ) :
    MixedBounds (Fintype.card ι) 0 (s.normSq P s.x).re (s.normSq U s.x).re R
      (s.mixedEnergy P) (s.normSq F s.x).re (mixedAlong s P U F)
      (2*K*(P s.x).re * mixedAlong s P P F) (mixedHessian s P F) := by
  refine ⟨mixedAlong_sq s P U F, ?_, mixedHessian_sq s hp F⟩
  simp [mixedAlong_self]

end PCF.ContinuationEstimates.Static.Pressure
