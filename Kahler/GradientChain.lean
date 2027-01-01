module

public import Kahler.Sobolev.MovingPoincare
public import Kahler.ScalarHessian
import Mathlib.Tactic.Ring

/-! # Scalar chain rule for the moving Dirichlet energy

The chain rule for squared lengths avoids any sign choice when the
derivative changes sign. Membership in the chosen space of tests is
checked separately.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

namespace MovingSlice

/-- Scalar C¹ chain rule along a fixed observable. -/
def Chain (a : MovingSlice ν) (f : X → ℝ) : Prop :=
  ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → Continuous g' →
    ∀ x, (a.grad (g ∘ f) x)^2 = (g' (f x))^2 * (a.grad f x)^2

variable {a : MovingSlice ν} {f : X → ℝ} {g g' : ℝ → ℝ}

/-- On a compact probability slice the chain identity supplies energy
integrability without requiring continuity of the transformed length. -/
theorem Chain.admissible [CompactSpace X] [OpensMeasurableSpace X] (h : a.Chain f)
    (cf : Continuous f) (ca : Continuous (a.grad f))
    (hg : ∀ t, HasDerivAt g (g' t) t) (cg : Continuous g') (hd : g ∘ f ∈ a.domain) :
    a.Admissible (g ∘ f) := by
  have c : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  refine ⟨hd, c.comp cf, ?_⟩
  simp_rw [h g g' hg cg]
  exact (((cg.comp cf).pow 2).mul (ca.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end MovingSlice

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ScalarHessian
open ComplexHessian
open scoped RealInnerProductSpace

variable {u : E → ℝ} {z : E} {g : ℝ → ℝ} {r : ℝ}

/-- Pointwise scalar chain rule for ∂, using only real differentiability
of u and of g at u(z). -/
theorem dz_comp_real (U V : E) (hu : DifferentiableAt ℝ u z)
    (hg : HasDerivAt g r (u z)) :
    dz U V (fun y => (g (u y) : ℂ)) z = r • dz U V (fun y => (u y : ℂ)) z := by
  have h₁ (w : E) : fderiv ℝ (fun y => (u y : ℂ)) z w = (fderiv ℝ u z w : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv w
  have h₂ (w : E) : fderiv ℝ (fun y => (g (u y) : ℂ)) z w =
      ((r * fderiv ℝ u z w : ℝ) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp z
      (hg.comp_hasFDerivAt z hu.hasFDerivAt)).fderiv w
  simp only [dz, h₁, h₂, Complex.ofReal_mul, Complex.real_smul]
  ring

theorem grad_comp_real (U V : ι → E) (hu : DifferentiableAt ℝ u z)
    (hg : HasDerivAt g r (u z)) :
    grad U V (fun y => (g (u y) : ℂ)) z = r • grad U V (fun y => (u y : ℂ)) z :=
  funext fun i => dz_comp_real (U i) (V i) hu hg

variable [Fintype ι] (U V : ι → E) (w : ι → ℝ)

/-- Contract the complex components in a fixed diagonal frame. -/
def gradientSquare (u : E → ℝ) (z : E) : ℝ :=
  let p := grad U V (fun y => (u y : ℂ)) z
  Wedge.metric w p p

theorem gradientSquare_comp (hu : DifferentiableAt ℝ u z) (hg : HasDerivAt g r (u z)) :
    gradientSquare U V w (g ∘ u) z = r^2 * gradientSquare U V w u z := by
  simp only [gradientSquare, Function.comp_apply, grad_comp_real U V hu hg, Wedge.metric,
    Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gradientSquare_nonneg (hw : ∀ i, 0 ≤ w i) (u : E → ℝ) (z : E) :
    0 ≤ gradientSquare U V w u z :=
  Wedge.metric_nonneg hw _

end ScalarHessian

namespace MovingSlice
open ScalarHessian

variable [Fintype ι] {a : MovingSlice ν} {f : X → ℝ}
  (param : X → E → X) (z : X → E) (U V : X → ι → E) (w : X → ι → ℝ)

/-- The coordinate system and the frame may depend on x. Only the
pullback at z(x) is differentiated. No choice of a smoothly varying
eigenbasis or normalization of the first metric derivatives is needed. -/
theorem Chain.of_frame (center : ∀ x, param x (z x) = x)
    (hf : ∀ x, DifferentiableAt ℝ (f ∘ param x) (z x))
    (metric : ∀ x (k : X → ℝ), DifferentiableAt ℝ (k ∘ param x) (z x) →
      (a.grad k x)^2 = gradientSquare (U x) (V x) (w x) (k ∘ param x) (z x)) :
    a.Chain f := by
  intro g g' hg _ x
  have h : HasDerivAt g (g' (f x)) ((f ∘ param x) (z x)) := by
    rw [Function.comp_apply, center]
    exact hg _
  have hd : DifferentiableAt ℝ ((g ∘ f) ∘ param x) (z x) :=
    h.differentiableAt.comp _ (hf x)
  rw [metric x _ hd, metric x _ (hf x)]
  exact gradientSquare_comp (U x) (V x) (w x) (hf x) h

/-- A concrete choice of gradient length for a slice equipped with
coordinate pullbacks and diagonal inverse metric weights. -/
def frameLength (k : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (gradientSquare (U x) (V x) (w x) (k ∘ param x) (z x))

theorem Chain.of_frameLength (center : ∀ x, param x (z x) = x)
    (hw : ∀ x i, 0 ≤ w x i) (hf : ∀ x, DifferentiableAt ℝ (f ∘ param x) (z x))
    (hgrad : a.grad = frameLength param z U V w) :
    a.Chain f := by
  refine Chain.of_frame param z U V w center hf (fun x k _ => ?_)
  rw [hgrad, frameLength, Real.sq_sqrt (gradientSquare_nonneg _ _ _ (hw x) _ _)]

end MovingSlice
end Kahler
