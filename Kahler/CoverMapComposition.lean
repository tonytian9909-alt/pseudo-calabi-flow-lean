module

public import Kahler.CoverMap
import Kahler.AtlasSmooth

/-! # Identities and composition of holomorphic pullbacks

At the evaluation point one may use any intermediate chart containing
its image. The row convention for complex derivatives puts the inner
map on the left in the matrix product.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  (a : ComplexCover ι κ M)

theorem mapsHolomorphically_id : a.MapsHolomorphically id where
  continuous := continuous_id
  smooth {i j y} hi hj := by
    have op := ((a.e i).trans (a.e j).symm).open_source
    have reg : ContDiffOn ℂ 1 (a.tr i j) ((a.e i).trans (a.e j).symm).source :=
      fun z hz => ((a.transition i j z hz.1 hz.2).of_le (by norm_num)).contDiffWithinAt
    exact (holomorphic_smooth op reg).contDiffAt (op.mem_nhds ⟨hi,hj⟩)
  unit hi hj := a.tr_unit hi hj

variable {a} {σ τ : M → M} {i j l : κ} {y : ι → ℂ}

omit [DecidableEq ι] in
/-- Membership conditions for the outer map at the intermediate point. -/
theorem inCharts_step (hj : τ (a.e i y) ∈ (a.e j).target)
    (hl : (σ ∘ τ) (a.e i y) ∈ (a.e l).target) :
    a.inCharts τ i j y ∈ (a.e j).source ∧
    σ (a.e j (a.inCharts τ i j y)) ∈ (a.e l).target := by
  refine ⟨(a.e j).map_target hj, ?_⟩
  rw [inCharts, Function.comp_apply, Function.comp_apply, (a.e j).right_inv hj]
  exact hl

theorem Potential.metricPull_id (b : a.Potential) : b.MetricPull b id :=
  fun _ _ _ hi hj => b.congruence hi hj

namespace MapsHolomorphically

theorem comp_local (k : a.MapsHolomorphically τ) (σ : M → M) (l : κ)
    (hi : y ∈ (a.e i).source) (hj : τ (a.e i y) ∈ (a.e j).target) :
    a.inCharts (σ ∘ τ) i l =ᶠ[𝓝 y] a.inCharts σ j l ∘ a.inCharts τ i j := by
  filter_upwards [k.chart_local hi hj] with z hz
  exact congrArg ((a.e l).symm ∘ σ) hz.symm

variable (h : a.MapsHolomorphically σ) (k : a.MapsHolomorphically τ)
include h k

theorem jac_comp_charts (hi : y ∈ (a.e i).source) (hj : τ (a.e i y) ∈ (a.e j).target)
    (hl : (σ ∘ τ) (a.e i y) ∈ (a.e l).target) :
    jac (a.inCharts (σ ∘ τ) i l) y =
      jac (a.inCharts τ i j) y * jac (a.inCharts σ j l) (a.inCharts τ i j y) := by
  obtain ⟨hs,ht⟩ := inCharts_step hj hl
  rw [jac_congr (k.comp_local σ l hi hj)]
  exact jac_comp ((h.smooth hs ht).differentiableAt (by simp))
    ((k.smooth hi hj).differentiableAt (by simp))

theorem comp : a.MapsHolomorphically (σ ∘ τ) where
  continuous := h.continuous.comp k.continuous
  smooth {i l y} hi hl := by
    obtain ⟨j,hj⟩ := a.covers (τ (a.e i y))
    obtain ⟨hs,ht⟩ := inCharts_step hj hl
    exact ((h.smooth hs ht).comp y (k.smooth hi hj)).congr_of_eventuallyEq
      (k.comp_local σ l hi hj)
  unit {i l y} hi hl := by
    obtain ⟨j,hj⟩ := a.covers (τ (a.e i y))
    rw [h.jac_comp_charts k hi hj hl, det_mul]
    obtain ⟨hs,ht⟩ := inCharts_step hj hl
    exact (k.unit hi hj).mul (h.unit hs ht)

end MapsHolomorphically

theorem Potential.MetricPull.comp {b b' b'' : a.Potential} (p : b.MetricPull b' σ)
    (h : a.MapsHolomorphically σ) (k : a.MapsHolomorphically τ) (q : b'.MetricPull b'' τ) :
    b.MetricPull b'' (σ ∘ τ) := by
  intro i l y hi hl
  obtain ⟨j,hj⟩ := a.covers (τ (a.e i y))
  obtain ⟨hs,ht⟩ := inCharts_step hj hl
  rw [q hi hj, p hs ht, h.jac_comp_charts k hi hj hl,
    (k.comp_local σ l hi hj).eq_of_nhds, conjTranspose_mul]
  simp only [Function.comp_apply, Matrix.mul_assoc]

end Kahler.ComplexCover
