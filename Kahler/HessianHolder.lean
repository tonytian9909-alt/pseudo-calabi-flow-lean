module

public import Kahler.SpatialHolderNorm
public import Kahler.EuclideanMatrix
import Mathlib.Basic.ENNReal.BigOperators

/-! # Spatial Hölder control of bilinear forms from the sum of the entry norms

A sum estimate for all entries pays no additional factor for the
number of coordinates. No symmetry, differentiability or time
regularity is needed for the conversion.
-/
@[expose] public section
namespace Kahler.Schauder
open scoped ENNReal

variable {d : ℕ} {T X : Type*} [MetricSpace X]
local notation "W" => EuclideanSpace ℝ (Fin d)

/-- The quotient commutes with evaluation in two fixed directions. -/
theorem hess_quotient_le_sum {β : ℝ} {I : Set T} {t : T} (ht : t ∈ I)
    (G : T → X → Hess W) (z : X × X) :
    ‖Little.quotient β (G t) z‖ₑ ≤
      ∑ i, ∑ j, Holder.spatial β I (fun r x => G r x (axis i) (axis j)) := by
  rw [← ofReal_norm]
  apply (ENNReal.ofReal_le_ofReal (hess_norm_le_sum _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ofReal_norm]
  apply le_trans _ (Holder.size_le_spatial ht)
  exact Holder.quotient_le (fun x => G t x (axis i) (axis j)) β z

end Kahler.Schauder
