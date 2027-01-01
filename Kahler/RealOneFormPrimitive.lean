module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # Smooth primitives of closed real one-forms

The symmetry condition uses the ordinary Fréchet derivative on an open
set. Smoothness of the primitive follows from its prescribed differential.
-/

@[expose] public section
namespace Kahler
open Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {A : E → E →L[ℝ] ℝ}

/-- A smooth closed real one-form on an open convex set is exact there. -/
theorem exists_real_primitive (op : IsOpen D) (cv : Convex ℝ D)
    (smooth : ContDiffOn ℝ ∞ A D)
    (closed : ∀ z ∈ D, ∀ v w, fderiv ℝ A z v w = fderiv ℝ A z w v) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f D ∧ ∀ z ∈ D, HasFDerivAt f (A z) z := by
  obtain ⟨f,df⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op
    (smooth.differentiableOn (by simp)) closed
  refine ⟨f,(contDiffOn_infty_iff_fderiv_of_isOpen op).mpr ⟨?_,?_⟩,df⟩
  · exact fun z hz => (df z hz).differentiableAt.differentiableWithinAt
  · exact smooth.congr fun z hz => (df z hz).fderiv

/-- Integrate locally without any convexity assumption on the original domain. -/
theorem exists_local_real_primitive {a : E} (op : IsOpen D) (ha : a ∈ D)
    (smooth : ContDiffOn ℝ ∞ A D)
    (closed : ∀ z ∈ D, ∀ v w, fderiv ℝ A z v w = fderiv ℝ A z w v) :
    ∃ (V : Set E) (f : E → ℝ), IsOpen V ∧ a ∈ V ∧ V ⊆ D ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ z ∈ V, HasFDerivAt f (A z) z := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op a ha
  obtain ⟨f,hf,df⟩ := exists_real_primitive isOpen_ball (convex_ball a r)
    (smooth.mono sub) (fun z hz => closed z (sub hz))
  exact ⟨ball a r,f,isOpen_ball,mem_ball_self hr,sub,hf,df⟩

end Kahler
