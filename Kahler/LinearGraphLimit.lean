module

public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Limits of linear observations of a common test space

The bound extends to the closure of the observed range. Neither
injectivity nor density in the whole ambient space is needed.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {Z E F : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Z →ₗ[ℝ] E} {T : Z →ₗ[ℝ] F} {C : ℝ}

/-- Existence, estimate, and independence of the approximating sequence. -/
theorem limit_of_linear_bound [CompleteSpace F] (hc : 0 ≤ C)
    (h : ∀ z, ‖T z‖ ≤ C * ‖D z‖) {v : ℕ → Z} {x : E}
    (dx : Tendsto (D ∘ v) atTop (𝓝 x)) :
    ∃ y : F, ‖y‖ ≤ C * ‖x‖ ∧
      ∀ w : ℕ → Z, Tendsto (D ∘ w) atTop (𝓝 x) → Tendsto (T ∘ w) atTop (𝓝 y) := by
  let U := (LinearMap.range D).topologicalClosure
  let j := D.codRestrict U (fun z =>
    (LinearMap.range D).le_topologicalClosure (LinearMap.mem_range_self D z))
  have hd : DenseRange j := by
    intro t
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact t.property
  let u : U := ⟨x,mem_closure_of_tendsto dx (Eventually.of_forall fun i => ⟨v i,rfl⟩)⟩
  let B := T.extendOfNorm j
  have b : ∀ z, ‖T z‖ ≤ C * ‖j z‖ := h
  refine ⟨B u,(B.le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (LinearMap.opNorm_extendOfNorm_le hd hc b) (norm_nonneg u)),?_⟩
  intro w dw
  have ju : Tendsto (j ∘ w) atTop (𝓝 u) := tendsto_subtype_rng.mpr dw
  exact ((B.continuous.tendsto u).comp ju).congr fun i =>
    LinearMap.extendOfNorm_eq hd ⟨C,b⟩ (w i)

end Kahler
