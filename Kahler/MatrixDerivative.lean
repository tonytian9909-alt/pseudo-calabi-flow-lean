module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Derivatives along matrix curves with a real parameter

The operator norm gives a Banach algebra, so the inverse is covered
by mathlib's derivative of Ring.inverse. No positivity is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped Matrix.Norms.Operator

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜] {s : ℝ}

/-- Evaluation at a fixed entry is continuous even in the operator norm. -/
def entry (i : ι) (j : κ) : Matrix ι κ 𝕜 →L[ℝ] 𝕜 where
  toLinearMap := Matrix.entryLinearMap ℝ 𝕜 i j
  cont := continuous_id.matrix_elem i j

theorem entry_hasDerivAt {g : ℝ → Matrix ι κ 𝕜} {g' : Matrix ι κ 𝕜}
    (h : HasDerivAt g g' s) (i : ι) (j : κ) : HasDerivAt (fun t => g t i j) (g' i j) s :=
  (entry (𝕜 := 𝕜) i j).hasFDerivAt.comp_hasDerivAt s h

theorem trace_hasDerivAt {g : ℝ → Matrix ι ι 𝕜} {g' : Matrix ι ι 𝕜}
    (h : HasDerivAt g g' s) :
    HasDerivAt (fun t => (g t).trace) g'.trace s :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => entry_hasDerivAt h i i

end Kahler.MatrixCalculus
