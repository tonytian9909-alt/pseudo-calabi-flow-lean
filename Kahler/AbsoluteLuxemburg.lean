module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Darvas's Luxemburg norm for the absolute-value weight

Darvas, *The Mabuchi geometry of finite energy classes*, arXiv:1409.2072v2,
§1.1, (1). For χ(t) = |t| one has χ(1) = 1. The reference volume V is
kept separate from the moving measure μ. In geometric applications the
identity μ(X) = V must be supplied by the volume calculation.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The infimum over strictly positive radii. Use on integrable functions
with positive reference volume. -/
def absoluteLuxemburg (μ : Measure X) (V : ℝ) (f : X → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ (∫ x, |f x / r| ∂μ) / V ≤ 1}

variable {μ : Measure X} {V r : ℝ} {f : X → ℝ}

/-- Every positive rescaling is integrable. The modular at radius r is
the absolute integral divided first by the reference volume, then by r. -/
theorem absoluteLuxemburg_scale (hf : Integrable f μ) (hr : 0 < r) (V : ℝ) :
    Integrable (fun x => |f x / r|) μ ∧
      (∫ x, |f x / r| ∂μ) / V = (∫ x, |f x| ∂μ) / V / r := by
  simp_rw [abs_div, abs_of_pos hr]
  exact ⟨hf.abs.div_const r, by rw [integral_div, div_right_comm]⟩

/-- When the mean is zero the infimum need not belong to the defining
set, since radius zero is excluded. -/
theorem absoluteLuxemburg_eq (hV : 0 < V) (hf : Integrable f μ) :
    absoluteLuxemburg μ V f = (∫ x, |f x| ∂μ) / V := by
  let m := (∫ x, |f x| ∂μ) / V
  have nonneg : 0 ≤ m := div_nonneg (integral_nonneg fun _ => abs_nonneg _) hV.le
  have test (s : ℝ) (hs : 0 < s) : (∫ x, |f x / s| ∂μ) / V ≤ 1 ↔ m ≤ s := by
    rw [(absoluteLuxemburg_scale hf hs V).2, div_le_one hs]
  have feasible {s : ℝ} (hs : m < s) : 0 < s ∧ (∫ x, |f x / s| ∂μ) / V ≤ 1 :=
    ⟨nonneg.trans_lt hs, (test s (nonneg.trans_lt hs)).mpr hs.le⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨m + 1,feasible (lt_add_one m)⟩ (fun s hs => (test s hs.1).mp hs.2) ?_
  intro s hs
  obtain ⟨t,lo,hi⟩ := exists_between hs
  exact ⟨t,feasible lo,hi⟩

end Kahler
