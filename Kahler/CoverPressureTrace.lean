module

public import Kahler.CoverAtlas
public import Kahler.CoverCurvature
public import Kahler.CofactorFrame
public import Kahler.ForwardTrace
import Mathlib.Analysis.MeanInequalities

/-! # Trace bounds for a fixed background and an arbitrary moving metric

The inverse trace is bounded below by the determinant alone. The Ricci
constant is chosen from the background before choosing a moving metric.
Neither estimate uses a potential difference or a flow.
-/
@[expose] public section
namespace Kahler

variable {ι : Type*} [Fintype ι]

/-- AM–GM on the reciprocals of the relative eigenvalues. -/
theorem Diagonal.inverse_trace_lower (hn : 0 < Fintype.card ι)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {F : ℝ} (hF : ∏ i, a i = Real.exp F) :
    (Fintype.card ι : ℝ) * Real.exp (-F / Fintype.card ι) ≤
      Wedge.trace (fun i => (a i)⁻¹) := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ))
    (fun i => (a i)⁻¹) (fun _ _ => zero_le_one) (by simpa using hp)
    (fun i _ => (inv_pos.mpr (ha i)).le)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul, Finset.prod_inv_distrib, hF, ← Real.exp_neg] at h
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← div_eq_mul_inv] at h
  exact (le_div_iff₀' hp).mp h

variable [DecidableEq ι]

theorem NormalPair.inverse_trace_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : NormalPair ι E) (hn : 0 < Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.exp (-(s.F s.x).re / Fintype.card ι) ≤ Wedge.trace s.w :=
  Diagonal.inverse_trace_lower hn s.pos (s.density_prod.symm.trans s.density_exp)

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M} (b : a.Potential)

theorem frame_trace_lower (u : a.Potential) (hn : 0 < Fintype.card ι) (x : M) :
    (Fintype.card ι : ℝ) * Real.exp (-b.ratio u x / Fintype.card ι) ≤
      Wedge.trace (b.frame u x).w := by
  have h := (b.frame u x).inverse_trace_lower hn
  change _ * Real.exp (-((b.frame u x).F 0).re / _) ≤ _ at h
  rwa [b.F_eq u x, Complex.ofReal_re] at h

theorem uniform_traceRicci [CompactSpace M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : a.Potential) x,
      |(b.frame u x).traceRicci| ≤ C * Wedge.trace (b.frame u x).w := by
  obtain ⟨C, hc, h⟩ := b.uniform_ricci
  exact ⟨C, hc, fun u x => (b.frame u x).traceRicci_bound (b.frame_ricci_bound u x (h u x))⟩

end ComplexCover.Potential
end Kahler
