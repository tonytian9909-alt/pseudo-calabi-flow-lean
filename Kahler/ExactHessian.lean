module

public import Kahler.DeRhamPrimitive

/-! # A global smooth potential gives a real primitive

Holomorphic changes of chart commute with multiplication by `i` on
tangent vectors. Thus the chartwise `dᶜv` glue to a real one-form whose
exterior derivative is the prescribed fundamental form.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Naturality of `dᶜ` only requires the pullback identity as a germ. -/
theorem ComplexCoordinates.dc_pullback {μ : Type*} [Fintype μ]
    {φ : (ι → ℂ) → μ → ℂ} {f : (ι → ℂ) → ℝ} {g : (μ → ℂ) → ℝ} {z : ι → ℂ}
    (dφ : DifferentiableAt ℂ φ z) (dg : DifferentiableAt ℝ g (φ z))
    (eq : f =ᶠ[𝓝 z] g ∘ φ) (u : ι → ℂ) :
    dc f z u = dc g (φ z) (fderiv ℝ φ z u) := by
  have complex_linear : fderiv ℝ φ z (Complex.I • u) = Complex.I • fderiv ℝ φ z u := by
    rw [dφ.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ φ z) Complex.I u
  rw [dc_apply, dc_apply, eq.fderiv_eq, fderiv_comp z dg (dφ.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply, complex_linear]

namespace ComplexCover.Form
variable {κ M : Type*} [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {T : a.Form} {v : M → ℝ}

/-- Exactness of the real form associated to a global complex Hessian.
Neither compactness nor positivity is required. -/
theorem deRham_of_hessian (hv : a.SmoothScalar v)
    (h : ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y) :
    Nonempty T.DeRhamPrimitive := by
  refine ⟨⟨fun i => dc (v ∘ a.e i), fun i => dc_smooth (hv i) (a.e i).open_source, ?_, ?_⟩⟩
  · intro i j y hi hj u
    apply dc_pullback ((a.transition i j y hi hj).differentiableAt (by simp))
      (((hv j).contDiffAt ((a.e j).open_source.mem_nhds (a.tr_mem hj))).differentiableAt (by simp))
    exact (a.tr_local hi hj).mono fun _ e => congrArg v e.symm
  · intro i y hy u w
    rw [← h i y hy]
    exact (fundamental_gram (((hv i).contDiffAt ((a.e i).open_source.mem_nhds hy)).of_le
      (by simp)) u w).symm

end ComplexCover.Form

namespace ComplexCover

/-- The global perturbation gives a primitive on every chart of the
original cover. No Poisson solver or compactness is needed. -/
theorem Potential.Represents.deRham {κ M : Type*} [DecidableEq ι]
    [TopologicalSpace M] {a : ComplexCover ι κ M}
    {b u : a.Potential} {φ : M → ℝ} (p : b.Represents u φ) (sm : a.SmoothScalar φ) :
    Nonempty ((Form.metric u).diff (Form.metric b)).DeRhamPrimitive :=
  Form.deRham_of_hessian sm fun _ _ hy => p.gram hy

end ComplexCover
end Kahler
