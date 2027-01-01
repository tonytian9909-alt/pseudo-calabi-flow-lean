module

public import Kahler.CoverMapComposition
import Kahler.HolomorphicSmooth

/-! # Biholomorphic changes of coordinates from first derivatives

Coordinate functions need only be complex differentiable on the valid
chart overlaps. Continuity keeps the image in the chosen target chart
locally. No values of the inverse chart outside its domain are used.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

structure ComplexDifferentiable (σ : M → M) : Prop where
  continuous : Continuous σ
  differentiable : ∀ ⦃i j : κ⦄ ⦃y : ι → ℂ⦄, y ∈ (a.e i).source →
    σ (a.e i y) ∈ (a.e j).target → DifferentiableAt ℂ (a.inCharts σ i j) y

variable {a} {σ : M → M} {e : M ≃ M} {i j : κ} {y : ι → ℂ}

theorem ComplexDifferentiable.smooth (h : a.ComplexDifferentiable σ)
    (hi : y ∈ (a.e i).source) (hj : σ (a.e i y) ∈ (a.e j).target) :
    ContDiffAt ℂ ∞ (a.inCharts σ i j) y := by
  have op := (a.e i).isOpen_inter_preimage ((a.e j).open_target.preimage h.continuous)
  have d : DifferentiableOn ℂ (a.inCharts σ i j)
      ((a.e i).source ∩ a.e i ⁻¹' σ ⁻¹' (a.e j).target) :=
    fun _ hz => (h.differentiable hz.1 hz.2).differentiableWithinAt
  exact (smooth_of_complex_differentiable op d).contDiffAt (op.mem_nhds ⟨hi,hj⟩)

theorem ComplexDifferentiable.inverse_germ (h : a.ComplexDifferentiable e)
    (hi : y ∈ (a.e i).source) (hj : e (a.e i y) ∈ (a.e j).target) :
    a.inCharts e.symm j i ∘ a.inCharts e i j =ᶠ[𝓝 y] id := by
  have c := h.continuous.continuousAt.comp ((a.e i).continuousAt hi)
  filter_upwards [(a.e i).open_source.mem_nhds hi,
    c.eventually ((a.e j).open_target.mem_nhds hj)] with z hs ht
  change e (a.e i z) ∈ (a.e j).target at ht
  simp only [inCharts, Function.comp_apply, (a.e j).right_inv ht, e.symm_apply_apply,
    (a.e i).left_inv hs, id_eq]

private theorem inverse_step (hi : y ∈ (a.e i).source) (hj : e (a.e i y) ∈ (a.e j).target) :
    a.inCharts e i j y ∈ (a.e j).source ∧
    e.symm (a.e j (a.inCharts e i j y)) ∈ (a.e i).target := by
  apply inCharts_step hj
  simpa only [Function.comp_apply, e.symm_apply_apply] using (a.e i).map_source hi

variable [DecidableEq ι]

theorem MapsHolomorphically.complexDifferentiable (h : a.MapsHolomorphically σ) :
    a.ComplexDifferentiable σ :=
  ⟨h.continuous, fun _ _ _ hi hj => (h.smooth hi hj).differentiableAt (by simp)⟩

theorem ComplexDifferentiable.jac_inverse (h : a.ComplexDifferentiable e)
    (k : a.ComplexDifferentiable e.symm)
    (hi : y ∈ (a.e i).source) (hj : e (a.e i y) ∈ (a.e j).target) :
    jac (a.inCharts e i j) y * jac (a.inCharts e.symm j i) (a.inCharts e i j y) = 1 := by
  obtain ⟨hs,ht⟩ := inverse_step hi hj
  exact jac_left_inverse (k.differentiable hs ht) (h.differentiable hi hj) (h.inverse_germ hi hj)

theorem ComplexDifferentiable.mapsHolomorphically (h : a.ComplexDifferentiable e)
    (k : a.ComplexDifferentiable e.symm) : a.MapsHolomorphically e where
  continuous := h.continuous
  smooth hi hj := h.smooth hi hj
  unit hi hj := by
    have eq := congrArg Matrix.det (h.jac_inverse k hi hj)
    rw [det_mul, det_one] at eq
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one eq)

theorem Potential.MetricPull.symm {b b' : a.Potential} (p : b.MetricPull b' e)
    (h : a.ComplexDifferentiable e) (k : a.ComplexDifferentiable e.symm) :
    b'.MetricPull b e.symm := by
  intro i j y hi hj
  obtain ⟨hs,ht⟩ := inverse_step hi hj
  have eq := k.jac_inverse (e := e.symm) h hi hj
  have pt := (k.inverse_germ (e := e.symm) hi hj).eq_of_nhds
  simp only [Equiv.symm_symm, Function.comp_apply, id_eq] at pt eq
  rw [p hs ht, pt]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.one_mul, Matrix.mul_assoc,
    ← conjTranspose_mul, eq, conjTranspose_one, Matrix.mul_one]

end Kahler.ComplexCover
