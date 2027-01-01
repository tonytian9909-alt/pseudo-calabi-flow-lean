module

public import LCMA.Holder
public import Kahler.HolderSpaces.ClassicalHolder
public import Mathlib.Topology.MetricSpace.Holder

/-! # Relating pointwise bounds, the extended seminorm and mathlib HolderWith -/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] {γ K : ℝ} {u : X → ℝ}

/-- The second term of the ordinary Hölder sum norm. The quotient is
zero on the diagonal, including on a one-point space. -/
def holderSeminorm (γ : ℝ) (u : X → ℝ) : ℝ≥0∞ :=
  ⨆ z, ‖Little.quotient γ u z‖ₑ

theorem holderSeminorm_le_iff (hk : 0 ≤ K) :
    holderSeminorm γ u ≤ ENNReal.ofReal K ↔ HolderBound γ K u := by
  simp only [holderSeminorm, iSup_le_iff, Prod.forall, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff hk, Little.quotient_le_iff hk]
  simp only [Real.norm_eq_abs, HolderBound]

theorem HolderBound.iff_holderWith {M : ℝ≥0} (hp : 0 < γ) :
    HolderBound γ M u ↔ HolderWith M (NNReal.mk γ hp.le) u := by
  constructor
  · intro h x y
    change edist (u x) (u y) ≤ (M : ℝ≥0∞) * edist x y ^ (↑(NNReal.mk γ hp.le) : ℝ)
    rw [NNReal.coe_mk, edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x y)
  · intro h x y
    simpa only [Real.dist_eq, NNReal.coe_mk] using h.dist_le x y

/-- A max-norm estimate at a fixed exponent, with no prior finiteness
assumption on the seminorm and including a zero bound. -/
theorem max_norm_le_iff [CompactSpace X] {v : C(X, ℝ)} (hk : 0 ≤ K) :
    max (ENNReal.ofReal ‖v‖) (holderSeminorm γ v) ≤ ENNReal.ofReal K ↔
      (∀ x, |v x| ≤ K) ∧ HolderBound γ K v := by
  rw [max_le_iff, ENNReal.ofReal_le_ofReal_iff hk, holderSeminorm_le_iff hk, v.norm_le hk]
  simp only [Real.norm_eq_abs]

end LCMA
