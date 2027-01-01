module

public import Kahler.HolderSpaces.JetCoordinates
public import Kahler.HolderSpaces.JetCoverSmooth
public import Kahler.HolderSpaces.JetCompact

/-! # Compact transfer of the coordinate norm

For each fixed exponent the higher norm is read off the actual field
and its two derivatives. Lowering the exponent gives the same scalar in
the prescribed strong coordinates.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Little

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} {α : ℝ} {f : X → ℝ}
  (lip : ∀ i, ChartBiLip (a.e i))
  (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source)

namespace Partition

/-- Max of the scalar norm and all three chart fields. Only exponents
in the open unit interval are used. The extension by zero makes the
function total on the index type of the estimates. -/
def holderNorm (w : a.Partition) (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then ‖w.ofChartBiLip lip h.1 h.2 hf‖ else 0

theorem holderNorm_eq (w : a.Partition) (ha : 0 < α) (lt : α < 1) :
    holderNorm lip hf w α = ‖w.ofChartBiLip lip ha lt hf‖ :=
  dite_eq_left ⟨ha,lt⟩

end Partition

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} {r : Realization X F}

namespace Coordinates
variable (c : Coordinates a ι r) (gap : r.β < α)

def restart : c.pieces.Strong α →ₗ[ℝ] E :=
  c.equiv.symm.toLinearEquiv.toLinearMap.comp (c.pieces.weaken r.pos gap)

theorem compact_restart : IsCompactOperator (c.restart gap) :=
  (c.pieces.compact_weaken r.pos gap).continuous_comp c.equiv.symm.continuous

theorem restart_eq (lt : α < 1) {v : E} (e : ∀ x, r.ev x (ι v) = f x) :
    c.restart gap (c.pieces.ofChartBiLip lip (r.pos.trans gap) lt hf) = v := by
  apply c.injective
  apply r.sep
  intro x
  rw [e, ← c.ev, restart, LinearMap.comp_apply]
  change Little.ev x (c.pieces.inclusion _ (c.equiv (c.equiv.symm _))) = _
  rw [c.equiv.apply_symm_apply, c.pieces.ev_weaken, c.pieces.ev_ofChartBiLip]

end Coordinates
end Kahler.ComplexCover
