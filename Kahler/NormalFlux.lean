module

public import Kahler.CofactorChange
public import Kahler.NormalBochner
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # Flux pairings for the normal member of a pair of potentials -/
@[expose] public section
noncomputable section
namespace Kahler.RealFlux

/-- Chain rule on the differentiated weight, for any coefficient density. -/
theorem pair_exp_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : ι → E) (C : E → Matrix ι ι ℂ) (f : E → ℂ) (K : ℝ)
    {Z : E → ℝ} {x : E} (hZ : DifferentiableAt ℝ Z x) :
    pair X Y C f (fun y => Real.exp (K * Z y ^ 2)) x =
      Real.exp (K * Z x ^ 2) * (2*K*Z x * pair X Y C f Z x) := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (K * z^2))
      (Real.exp (K * Z x ^ 2) * (2*K*Z x)) (Z x) := by
    convert (((hasDerivAt_id' (Z x)).pow 2).const_mul K).exp using 1
    norm_num
    ring
  have d := h.comp_hasFDerivAt x hZ.hasFDerivAt
  have e (v : E) : fderiv ℝ (fun y => Real.exp (K * Z y ^ 2)) x v =
      Real.exp (K * Z x ^ 2) * (2*K*Z x) * fderiv ℝ Z x v := by
    exact DFunLike.congr_fun d.fderiv v
  unfold pair
  rw [← along X Y (show DifferentiableAt ℝ (fun y => Real.exp (K * Z y ^ 2)) x from
    d.differentiableAt), ← along X Y hZ]
  simp only [e, mul_assoc, ← Finset.mul_sum]

end Kahler.RealFlux

namespace Kahler.NormalPair
open ComplexHessian MatrixCalculus RealFlux
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem base_contractions (s : NormalPair ι E) (u : E → ℂ) {f : E → ℂ}
    (hf : DifferentiableAt ℝ f s.x) (hr : ∀ᶠ z in 𝓝 s.x, conj (f z) = f z) :
    Contractions s.X s.Y (cofactor s.g₀) f u s.x 1 (s.normalLap f) (s.normalPairing u f) := by
  have hc : cofactor s.g₀ s.x = ((1:ℝ) : ℂ) • weights (fun _ => 1) := by
    simp [cofactor, NormalPair.g₀, s.base, weights]
  refine ⟨density_trace _ _ hc _, ?_⟩
  have h := density_pair s.X s.Y hc u hf hr
  simp only [Wedge.metric, one_mul] at h
  rw [one_mul]
  exact h

end Kahler.NormalPair
