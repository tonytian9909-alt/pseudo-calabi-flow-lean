module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Divergence on a product with a real line

The two components of a vector field may each depend on both variables.
Only the diagonal blocks of the derivative contribute to the trace.
-/
@[expose] public section
namespace Kahler
open LinearMap

theorem trace_prod_blocks {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (A : E × F →ₗ[R] E × F) :
    trace R _ A = trace R _ ((fst R E F ∘ₗ A) ∘ₗ inl R E F) +
      trace R _ ((snd R E F ∘ₗ A) ∘ₗ inr R E F) := by
  rw [trace_comp_comm' (inl R E F), trace_comp_comm' (inr R E F), ← map_add]
  apply congrArg (trace R _)
  ext p <;> simp

theorem trace_fderiv_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E × ℝ → E × ℝ} {x : E} {s : ℝ}
    (hd : DifferentiableAt ℝ V (x,s)) :
    trace ℝ _ (fderiv ℝ V (x,s)).toLinearMap =
      trace ℝ _ (fderiv ℝ (fun y => (V (y,s)).1) x).toLinearMap +
        deriv (fun t => (V (x,t)).2) s := by
  have space := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)).fst.fderiv
  have time := (hd.hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)).snd.hasDerivAt.deriv
  have scalar (f : ℝ →ₗ[ℝ] ℝ) : trace ℝ _ f = f 1 := by
    have eq : f.smulRight (1 : ℝ) = f := by ext; simp
    simpa only [eq] using trace_smulRight f 1
  simp only [Function.comp_apply] at space time
  rw [trace_prod_blocks, scalar, space, time]
  rfl

end Kahler
