module

public import Kahler.CofactorChange

/-! # Self-pairing of a real Hessian test

For a real scalar the change of its antiholomorphic differential also
determines the change of its holomorphic differential. The observable
in a Hessian test may therefore be replaced by the scalar itself.
-/
@[expose] public section
noncomputable section
namespace Kahler.RealFlux.TestChange
open Matrix ScalarHessian
open scoped ComplexConjugate Topology

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Matrix ι ι ℂ}
  {X Y : ι → E} {f u : E → ℂ} {x : E} {X' Y' : ι → V} {f' u' : V → ℂ} {y : V}

theorem self (h : TestChange A X Y f u x X' Y' f' u' y)
    (df : DifferentiableAt ℝ f x) (rf : ∀ᶠ z in 𝓝 x, conj (f z) = f z)
    (df' : DifferentiableAt ℝ f' y) (rf' : ∀ᶠ z in 𝓝 y, conj (f' z) = f' z) :
    TestChange A X Y f f x X' Y' f' f' y := by
  refine ⟨h.hessian, ?_, h.df⟩
  funext i
  have he := congrArg (fun v => conj (v i)) h.df
  simpa only [dbar_real _ _ df' rf', dbar_real _ _ df rf, starRingEnd_self_apply,
    mulVec, dotProduct, Matrix.map_apply, _root_.map_sum, map_mul, grad] using he

end Kahler.RealFlux.TestChange
