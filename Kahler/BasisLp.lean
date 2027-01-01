module

public import Kahler.BasisMultilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Lᵖ bounds for multilinear fields from their real components

The measure and domain are arbitrary. Using eLpNorm keeps the result
valid when some components have infinite norm.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {I E B Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ENNReal} {j : ℕ} {T : Ω → E [×j]→L[ℝ] B}

private theorem basis_eval_measurable (hT : AEStronglyMeasurable T μ) (x : Fin j → E) :
    AEStronglyMeasurable (fun y => T y x) μ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) B x).continuous.comp_aestronglyMeasurable hT

/-- Each component has norm at most that of the field, without dimension loss. -/
theorem eLpNorm_basis_apply_le (b : Module.Basis I ℝ E) (unit : ∀ i, ‖b i‖ ≤ 1)
    (hT : AEStronglyMeasurable T μ) (w : Fin j → I) :
    eLpNorm (fun y => T y (b ∘ w)) p μ ≤ eLpNorm T p μ :=
  eLpNorm_mono (basis_eval_measurable hT _) fun y => norm_basis_apply_le b unit (T y) w

variable [Fintype I]

/-- Minkowski after expansion in the real basis. -/
theorem eLpNorm_le_sum_basis (b : Module.Basis I ℝ E)
    (coords : ∀ (x : E) (i : I), ‖b.repr x i‖ ≤ ‖x‖)
    (hT : AEStronglyMeasurable T μ) (hp : 1 ≤ p) :
    eLpNorm T p μ ≤ ∑ w : Fin j → I, eLpNorm (fun y => T y (b ∘ w)) p μ := by
  let f (w : Fin j → I) (y : Ω) := ‖T y (b ∘ w)‖
  calc
    _ ≤ eLpNorm (∑ w, f w) p μ := by
      apply eLpNorm_mono_real hT
      intro y
      rw [Finset.sum_apply]
      exact opNorm_le_sum_basis b coords (T y)
    _ ≤ ∑ w, eLpNorm (f w) p μ := eLpNorm_sum_le hp
    _ = _ := Finset.sum_congr rfl fun w _ =>
      eLpNorm_norm _ (basis_eval_measurable hT (b ∘ w))

/-- If each component is bounded by L, degree j costs at most (dim E)ʲ.
For j = 0 the single component gives the original bound. -/
theorem eLpNorm_le_of_basis (b : Module.Basis I ℝ E)
    (coords : ∀ (x : E) (i : I), ‖b.repr x i‖ ≤ ‖x‖)
    (hT : AEStronglyMeasurable T μ) (hp : 1 ≤ p) {L : ENNReal}
    (cap : ∀ w : Fin j → I, eLpNorm (fun y => T y (b ∘ w)) p μ ≤ L) :
    eLpNorm T p μ ≤ (Fintype.card I : ENNReal) ^ j * L := by
  refine (eLpNorm_le_sum_basis b coords hT hp).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] using Finset.sum_le_sum (s := Finset.univ) (fun w _ => cap w)

end Kahler
