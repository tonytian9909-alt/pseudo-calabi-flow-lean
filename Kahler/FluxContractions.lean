module

public import Kahler.RealFlux
public import Kahler.CofactorFrame

/-! # Two scalar contractions needed for integration by parts

Only the Hessian of f and the two covectors enter. The density is included
on both sides. No derivative of the choice of frame occurs.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian ScalarHessian MatrixCalculus Filter
open scoped ComplexConjugate Topology Matrix.Norms.Operator

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace RealFlux

/-- Both sides are evaluated in a single fixed coordinate system. -/
structure Contractions (X Y : ι → E) (C : E → Matrix ι ι ℂ) (f u : E → ℂ)
    (x : E) (ρ lap pairing : ℝ) : Prop where
  hessian : (C x * gram X Y f x).trace.re = ρ * lap
  along : (∑ j, ∑ i, dz (X i) (Y i) u x * coeff X Y C f j i x).re = ρ * pairing

variable {X Y : ι → E} {C : E → Matrix ι ι ℂ} {f u : E → ℂ} {x : E}
    {ρ lap pairing : ℝ}

/-- For a real-valued observable the contraction is the pairing used
by the real chart. Agreement only in a neighbourhood suffices. -/
theorem Contractions.real_pair (h : Contractions X Y C f u x ρ lap pairing)
    {v : E → ℝ} (hv : (fun y => (v y : ℂ)) =ᶠ[𝓝 x] u) :
    pair X Y C f v x = ρ * pairing := by
  unfold pair
  simp only [dz_congr _ _ hv]
  exact h.along

end RealFlux

namespace NormalPair
variable [DecidableEq ι] (s : NormalPair ι E) {f : E → ℂ} (u : E → ℂ)

theorem contractions (hf : DifferentiableAt ℝ f s.x)
    (hr : ∀ᶠ z in 𝓝 s.x, conj (f z) = f z) :
    RealFlux.Contractions s.X s.Y (cofactor s.g) f u s.x s.density (s.lap f)
      (Wedge.metric s.w (grad s.X s.Y u s.x) (grad s.X s.Y f s.x)) :=
  ⟨s.trace_cofactor f, s.pair_cofactor u hf hr⟩

theorem mixed_contractions (hf : DifferentiableAt ℝ f s.x)
    (hr : ∀ᶠ z in 𝓝 s.x, conj (f z) = f z) :
    RealFlux.Contractions s.X s.Y (mixedCofactor s.g s.g₀) f u s.x s.density
      (Wedge.contract s.w (s.hess f))
      (Wedge.pair s.w (grad s.X s.Y u s.x) (grad s.X s.Y f s.x)) :=
  ⟨s.trace_mixedCofactor f, s.pair_mixedCofactor u hf hr⟩

end NormalPair
end Kahler
