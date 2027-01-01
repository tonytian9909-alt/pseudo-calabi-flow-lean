module

public import Kahler.UpperTest

/-! # Continuous envelopes for the upper test condition

Maximality is with respect to pointwise order. A positive affine change
of the obstacle transports all competitors in both directions.
-/
@[expose] public section
namespace Kahler.ComplexCover

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]

def IsUpperEnvelope (a : ComplexCover ι κ M) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ)
    (f w : M → ℝ) : Prop :=
  IsGreatest {u : M → ℝ | Continuous u ∧ a.UpperTest θ u ∧ u ≤ f} w

namespace IsUpperEnvelope

variable {a : ComplexCover ι κ M} {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
  {f w : M → ℝ} (h : a.IsUpperEnvelope θ f w)
include h

theorem cont : Continuous w := h.1.1

theorem test : a.UpperTest θ w := h.1.2.1

theorem le : w ≤ f := h.1.2.2

/-- A competitor below cf − s pulls back to one below f by adding s
and dividing by c. This gives maximality for the rescaled form. -/
theorem affine {c : ℝ} (hc : 0 < c) (s : ℝ) :
    a.IsUpperEnvelope (fun i y => (c : ℂ) • θ i y)
      (fun x => c * f x - s) (fun x => c * w x - s) := by
  refine ⟨⟨(continuous_const.mul h.cont).sub continuous_const, (h.test.scale hc).sub_const s,
    fun x => sub_le_sub (mul_le_mul_of_nonneg_left (h.le x) hc.le) le_rfl⟩, ?_⟩
  rintro u ⟨cu, tu, hu⟩
  have transfer (v : M → ℝ) :
      (fun x => c⁻¹ * (u x + s)) ≤ v ↔ u ≤ (fun x => c * v x - s) :=
    forall_congr' fun _ => (inv_mul_le_iff₀ hc).trans le_sub_iff_add_le.symm
  apply (transfer w).mp
  refine h.2 ⟨continuous_const.mul (cu.add continuous_const), ?_, (transfer f).mpr hu⟩
  simpa only [sub_neg_eq_add, Complex.coe_smul, inv_smul_smul₀ hc.ne'] using
    (tu.sub_const (-s)).scale (inv_pos.mpr hc)

theorem sub_const (s : ℝ) :
    a.IsUpperEnvelope θ (fun x => f x - s) (fun x => w x - s) := by
  simpa only [Complex.ofReal_one, one_smul, one_mul] using h.affine zero_lt_one s

end IsUpperEnvelope
end Kahler.ComplexCover
