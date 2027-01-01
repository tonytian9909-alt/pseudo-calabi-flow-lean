module

public import Kahler.CoverIntrinsicRicci

/-! # Turning the Hermitian Ricci bound into a Riemannian bound

No dimension or volume factor enters the comparison. Both tensors
are evaluated on the same real tangent vector.
-/
@[expose] public section
namespace Kahler
open MatrixCalculus Bundle
open scoped ComplexOrder Manifold ContDiff

variable {ι : Type*} [Fintype ι]

theorem MatrixCalculus.realMetricForm_nonneg {G : Matrix ι ι ℂ}
    (h : G.PosSemidef) (v : ι → ℂ) : 0 ≤ realMetricForm G v v := by
  have nn := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (star v))).1
  rw [star_star] at nn
  exact mul_nonneg zero_le_two nn

namespace ComplexCover.Potential

/-- Lower Ricci bound in the metric of the same potential. -/
def RicciLower {κ X : Type*} [DecidableEq ι] [TopologicalSpace X] {a : ComplexCover ι κ X} (k : a.Potential) (K : ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source →
    (k.chartRicci i y + (K : ℂ) • k.metric i y).PosSemidef

variable {κ X : Type*} [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {K : ℝ}

/-- Pass from the Hermitian matrix inequality to all real velocities. -/
theorem RicciLower.real (lower : k.RicciLower K) {i : κ} {y : ι → ℂ}
    (hi : y ∈ (a.e i).source) (v : ι → ℂ) :
    -K * realMetricForm (k.metric i y) v v ≤ realMetricForm (k.chartRicci i y) v v := by
  have h := realMetricForm_nonneg (lower i y hi) v
  rw [Complex.coe_smul, ← realMetricFormCLM_apply, map_add, map_smul] at h
  change 0 ≤ realMetricForm (k.chartRicci i y) v v + K * realMetricForm (k.metric i y) v v at h
  simpa only [neg_mul, neg_le_iff_add_nonneg, add_comm] using h

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

def RealRicciLower (k : a.Potential) (K : ℝ) : Prop :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.tangentMetric
  letI : IsContMDiffRiemannianBundle J 2 E (fun y : X => TangentSpace J y) := k.metricRegular_two
  ManifoldRicciLower (M := X) J K

theorem RicciLower.intrinsic (lower : k.RicciLower K) : k.RealRicciLower K := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.tangentMetric
  let _ : IsContMDiffRiemannianBundle J 2 E (fun y : X => TangentSpace J y) := k.metricRegular_two
  refine manifoldRicciLower_of_chart (M := X) J (K := K) ?_
  intro x v
  rw [k.chartForm_eq]
  change -K * k.pullbackMetric (a.index x) (a.point x) v v ≤ k.realRicci x v v
  rw [k.pullbackMetric_eq (a.point_mem x), k.realRicci_chart]
  exact lower.real (a.point_mem x) v

end ComplexCover.Potential
end Kahler
