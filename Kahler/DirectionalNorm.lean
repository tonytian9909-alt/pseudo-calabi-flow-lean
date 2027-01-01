module

public import Kahler.Parabolic.SpatialDifferenceQuotient
public import Kahler.HolderSpaces.UnitBallNorm
import Mathlib.Tactic.Positivity

/-! # Reading ordinary operator norms from directional Schauder bounds -/
@[expose] public section
namespace Kahler.Spatial
open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {α K : ℝ} {f : E → ℝ} {k j : ℕ}

/-- The scalar directional estimates give exactly the same constant for
the Fréchet derivative, without a factor counting coordinate directions. -/
theorem Bound.iterated (h : Bound α U K k f) (op : IsOpen U)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hj : j ≤ k) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  have hK := (abs_nonneg _).trans (h.zero.sup x hx)
  induction j generalizing k f with
  | zero => simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h.zero.sup x hx
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      apply ContinuousMultilinearMap.opNorm_le_bound hK
      intro m
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      obtain ⟨g,d,b⟩ := h.2 v hv.le
      let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have reg (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
        (smooth y hy).fderiv_right (by simp)
      have eq (y) (hy : y ∈ U) : g =ᶠ[𝓝 y] L ∘ fderiv ℝ f := by
        filter_upwards [op.mem_nhds hy] with z hz
        exact (d z hz).unique (((smooth z hz).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v)
      have sg (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ g y :=
        (L.contDiff.contDiffAt.comp y (reg y hy)).congr_of_eventuallyEq (eq y hy)
      have cap := ih b sg (Nat.le_of_succ_le_succ hj)
      rw [((eq x hx).iteratedFDeriv ℝ j).eq_of_nhds,
        L.iteratedFDeriv_comp_left (reg x hx) (by simp)] at cap
      exact ContinuousMultilinearMap.le_of_opNorm_le cap m

end Kahler.Spatial
