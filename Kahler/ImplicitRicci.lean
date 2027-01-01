module

public import Kahler.ImplicitTrace
public import Kahler.TraceDomination
import Mathlib.Tactic.Abel

/-! # Ricci lower bound after an implicit Monge–Ampère step

The old metric only enters through its positivity. The lower Ricci
bound R of the background and the scaled trace bound D give 1 + R D
as the coefficient of the inverse step.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {t R D : ℝ}

theorem Represents.implicit_ricci_lower (h : v.Represents u (fun x => -t * b.ratio v x))
    (ht : 0 < t) (hR : 0 ≤ R) (hD : 0 < D) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source)
    (lower : (b.chartRicci i y + (R : ℂ) • b.metric i y).PosSemidef)
    (bound : t * Wedge.trace (b.frame v (a.e i y)).w ≤ D) :
    (v.chartRicci i y + (((1 + R * D) / t : ℝ) : ℂ) • v.metric i y).PosSemidef := by
  have cmp := b.trace_domination_at v (div_pos ht hD).le hy (by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD, one_mul]
    exact bound)
  rw [Complex.coe_smul] at lower cmp ⊢
  have e := h.implicit_ricci hy
  rw [smul_sub] at e
  have pu : (u.metric i y).PosDef := u.positive i y hy
  have q := ((lower.smul ht.le).add pu.posSemidef).add ((cmp.smul hD.le).smul hR)
  rw [smul_add, smul_comm t R, smul_sub, smul_smul D, mul_div_cancel₀ _ hD.ne', smul_sub,
    smul_smul R D] at q
  have p : (t • v.chartRicci i y + (1 + R * D) • v.metric i y).PosSemidef := by
    rw [sub_eq_iff_eq_add.mp e, add_smul, one_smul]
    convert q using 1
    abel
  simpa only [smul_add, inv_smul_smul₀ ht.ne', smul_smul, ← div_eq_inv_mul] using
    p.smul (inv_nonneg.mpr ht.le)

end Kahler.ComplexCover.Potential
