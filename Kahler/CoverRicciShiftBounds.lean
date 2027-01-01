module

public import Kahler.CompactCover
public import Kahler.CompactRicci
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # A fixed Ricci form relative to any positive metric

First choose a bound on compact coordinate pieces. On overlaps the
same congruence acts on both forms, so the constant obtained from a
finite subcover works throughout every chart, even a noncompact one.
-/
@[expose] public section
namespace Kahler
open Matrix Filter Set
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι : Type*}

namespace MatrixCalculus
variable {G R : Matrix ι ι ℂ} {C t : ℝ}

private theorem perturb_nonneg (hg : G.PosDef) (lower : (R + (C : ℂ) • G).PosSemidef)
    (ht : 0 ≤ t) (small : t * C < 1) : (G + t • R).PosDef := by
  have eq : (C : ℂ) • G = C • G := by
    ext i j : 1
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [eq] at lower
  have pos := (hg.smul (sub_pos.mpr small)).add_posSemidef (lower.smul ht)
  rw [sub_smul, one_smul, smul_add, smul_smul] at pos
  convert pos using 1
  abel

/-- The signed parameter can vary on a two-sided neighborhood of zero. -/
theorem posDef_of_form_bounds (hg : G.PosDef)
    (bounds : (R + (C : ℂ) • G).PosSemidef ∧ ((C : ℂ) • G - R).PosSemidef)
    (small : |t| * C < 1) : (G + t • R).PosDef := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at small
    exact perturb_nonneg hg bounds.1 h small
  rw [abs_of_nonpos h] at small
  have low : (-R + (C : ℂ) • G).PosSemidef := by
    rw [add_comm, ← sub_eq_add_neg]
    exact bounds.2
  simpa only [neg_smul, smul_neg, neg_neg] using perturb_nonneg hg low (neg_nonneg.mpr h) small

end MatrixCalculus

namespace ComplexCover.Potential
open MatrixCalculus ComplexHessian ComplexCoordinates
variable {κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  (b u : a.Potential)

/-- Both the reference for Ricci curvature and the metric used to
measure the form are fixed before choosing the common constant. -/
theorem chartRicci_bounds [CompactSpace M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (C : ℂ) • u.metric i y).PosSemidef ∧
      ((C : ℂ) • u.metric i y - b.chartRicci i y).PosSemidef := by
  let P (D : ℝ) (x : M) := ∀ j z, z ∈ (a.e j).source → a.e j z = x →
    (b.chartRicci j z + (D : ℂ) • u.metric j z).PosSemidef ∧
    ((D : ℂ) • u.metric j z - b.chartRicci j z).PosSemidef
  suffices hs : ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≥ C, ∀ x ∈ (univ : Set M), P D x by
    obtain ⟨C, hc, h⟩ := hs
    exact ⟨C, hc, fun i y hy => h C le_rfl _ (mem_univ _) i y hy rfl⟩
  refine a.uniform_of_charts isCompact_univ P ?_
  intro i K hc hk
  have cg : ContinuousOn (u.metric i) K := fun _ hy =>
    (contDiff_gram X Y (u.smooth_at (hk hy)) (m := 2) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC,h⟩ := compact_form_bounds hc cg ((b.continuous_chartRicci i).mono hk)
    (fun y hy => u.positive i y (hk hy)) (fun _ hy => b.chartRicci_hermitian (hk hy))
  refine ⟨C, hC, ?_⟩
  intro D hd y hy j z hz he
  have hj : a.e j z ∈ (a.e i).target := he.symm ▸ (a.e i).map_source (hk hy)
  have e : a.tr j i z = y := by
    change (a.e i).symm (a.e j z) = y
    rw [he, (a.e i).left_inv (hk hy)]
  apply form_bounds_congruence (u.congruence hz hj) (b.chartRicci_transition hz hj)
  rw [e]
  exact h D hd y hy

/-- This is a pointwise condition on every chart of the cover. -/
def RicciPositive (t : ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → (u.metric i y + t • b.chartRicci i y).PosDef

theorem eventually_ricciPositive [CompactSpace M] :
    ∀ᶠ t in 𝓝 (0 : ℝ), b.RicciPositive u t := by
  obtain ⟨C, _, h⟩ := b.chartRicci_bounds u
  have c : Continuous (fun t : ℝ => |t| * C) := continuous_id.abs.mul continuous_const
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < 1 :=
    c.continuousAt (Iio_mem_nhds (by simp))
  exact small.mono fun _ ht i y hy => posDef_of_form_bounds (u.positive i y hy) (h i y hy) ht

end ComplexCover.Potential
end Kahler
