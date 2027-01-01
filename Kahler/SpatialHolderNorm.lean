module

public import Kahler.HolderSpaces.LittleHolder
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Group.Real

/-! # The sum norm and the uniform spatial Hölder norm

Take the supremum over parameters after adding both terms of each
slice norm. Keep infinite values for unbounded functions. No continuity
of the difference quotient on the diagonal is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.Holder
open scoped ENNReal NNReal

variable {X T E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β U V : ℝ} {f : X → E} {g : T → X → E} {I : Set T}

/-- Supremum norm plus the full two-point seminorm. -/
def size (β : ℝ) (f : X → E) : ℝ≥0∞ :=
  (⨆ x, ‖f x‖ₑ) + ⨆ z, ‖Little.quotient β f z‖ₑ

/-- Uniform spatial norm, without a time modulus. -/
def spatial (β : ℝ) (I : Set T) (g : T → X → E) : ℝ≥0∞ :=
  ⨆ t ∈ I, size β (g t)

theorem size_le (hu : 0 ≤ U) (hv : 0 ≤ V) (sup : ∀ x, ‖f x‖ ≤ U)
    (osc : ∀ x y, ‖f x - f y‖ ≤ dist x y ^ β * V) :
    size β f ≤ ENNReal.ofReal (U + V) := by
  rw [size, ENNReal.ofReal_add hu hv]
  refine add_le_add (iSup_le fun x => ?_) (iSup_le fun z => ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (sup x)
  · rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases z with ⟨x,y⟩
    by_cases eq : x = y
    · simpa [eq] using hv
    rw [Little.norm_quotient, div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr eq) β), mul_comm]
    exact osc x y

theorem spatial_le (hu : 0 ≤ U) (hv : 0 ≤ V) (sup : ∀ t ∈ I, ∀ x, ‖g t x‖ ≤ U)
    (osc : ∀ t ∈ I, ∀ x y, ‖g t x - g t y‖ ≤ dist x y ^ β * V) :
    spatial β I g ≤ ENNReal.ofReal (U + V) :=
  iSup_le fun t => iSup_le fun ht => size_le hu hv (sup t ht) (osc t ht)

theorem quotient_le (f : X → E) (β : ℝ) (z : X × X) :
    ‖Little.quotient β f z‖ₑ ≤ size β f :=
  (le_iSup (fun p => ‖Little.quotient β f p‖ₑ) z).trans le_add_self

theorem size_le_spatial {t : T} (ht : t ∈ I) : size β (g t) ≤ spatial β I g :=
  le_iSup₂_of_le t ht le_rfl

/-- Recover an increment from one bounded quotient. -/
theorem norm_sub_le {x y : X} (hv : 0 ≤ V)
    (h : ‖Little.quotient β f (x,y)‖ₑ ≤ ENNReal.ofReal V) :
    ‖f x - f y‖ ≤ dist x y ^ β * V := by
  by_cases eq : x = y
  · rw [eq, sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg dist_nonneg _) hv
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hv, Little.norm_quotient,
    div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr eq) β), mul_comm V] at h
  exact h

theorem uniformContinuous (hp : 0 < β) (fin : size β f < ⊤) : UniformContinuous f := by
  let M := (size β f).toNNReal
  have holder : HolderWith M ⟨β,hp.le⟩ f := by
    intro x y
    change edist (f x) (f y) ≤ (M : ℝ≥0∞) * edist x y ^ β
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, mul_comm]
    apply norm_sub_le M.coe_nonneg
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal fin.ne]
    exact quotient_le _ _ _
  exact holder.uniformContinuous hp

theorem size_le_little [CompactSpace X] (u : Little.Space β X E) :
    size β (Little.forget u) ≤ ENNReal.ofReal (2 * ‖u‖) := by
  rw [two_mul]
  exact size_le (norm_nonneg _) (norm_nonneg _) (Little.norm_ev_le u) (Little.norm_sub_le u)

end Kahler.Holder
