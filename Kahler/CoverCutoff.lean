module

public import Kahler.CoverResolvent

/-! # Cutoffs on a compact complex cover

All length estimates refer to the complex gradient. The size K
bounds its square after rescaling the metric by the inverse of r.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (u : a.Potential)

theorem length_zero_of_notMem_tsupport {ξ : X → ℝ} {x : X} (hx : x ∉ tsupport ξ) :
    u.length ξ x = 0 := by
  have t : Tendsto (a.e (a.index x)) (𝓝 (a.point x)) (𝓝 x) := by
    simpa only [point_eq] using ((a.e _).continuousAt (a.point_mem x)).tendsto
  have e : complexify (ξ ∘ a.e (a.index x)) =ᶠ[𝓝 (a.point x)] 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto t] with y hy
    simp only [complexify, Function.comp_apply, Pi.zero_apply] at hy ⊢
    rw [hy, Complex.ofReal_zero]
  have p : ScalarHessian.grad ComplexCoordinates.X Y
      (complexify (ξ ∘ a.e (a.index x))) (a.point x) = 0 := by
    rw [ScalarHessian.grad_congr _ _ e]
    ext
    simp [ScalarHessian.grad, dz]
  have zero : MixedGradient.tensor (0 : ι → ℂ) = 0 := by ext; simp [MixedGradient.tensor]
  simp [length, chartNormSq, p, zero]

/-- The inner set and the support neighborhood can be arbitrary. -/
structure ScaledCutoff (J S : Set X) (r K : ℝ) (ξ : X → ℝ) : Prop where
  twice : a.Twice ξ
  unit : ∀ x, ξ x ∈ Icc (0 : ℝ) 1
  one : ∀ x ∈ J, ξ x = 1
  support : tsupport ξ ⊆ S
  gradient : ∀ x ∈ S, r * (u.length ξ x)^2 ≤ K

variable {u} {ξ : X → ℝ} {J S : Set X} {r K : ℝ}

theorem ScaledCutoff.inner (h : u.ScaledCutoff J S r K ξ) : J ⊆ tsupport ξ :=
  fun x hx => subset_tsupport ξ (Function.mem_support.mpr ((h.one x hx).trans_ne one_ne_zero))

theorem ScaledCutoff.le (h : u.ScaledCutoff J S r K ξ) (x : X) : ξ x ^ 2 ≤ 1 :=
  pow_le_one₀ (h.unit x).1 (h.unit x).2

end Kahler.ComplexCover.Potential
