module

public import Kahler.MetricCurvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Symmetry and polarization of the real Ricci tensor

The first Bianchi identity expresses the antisymmetric part of the
contraction as the trace of a curvature operator. That operator is skew
for the metric, so its trace vanishes.
-/
@[expose] public section
namespace Kahler
open Filter LinearMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem ricciContraction_add_left (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v w t : E) :
    ricciContraction Γ x (v + w) t = ricciContraction Γ x v t + ricciContraction Γ x w t := by
  unfold ricciContraction
  rw [← map_add]
  congr 1
  refine LinearMap.ext fun u => ?_
  simp [curvatureEnd]
  abel

theorem ricciContraction_add_right (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v w t : E) :
    ricciContraction Γ x v (w + t) = ricciContraction Γ x v w + ricciContraction Γ x v t := by
  unfold ricciContraction
  rw [← map_add]
  congr 1
  refine LinearMap.ext fun u => ?_
  simp [curvatureEnd]
  abel

variable [FiniteDimensional ℝ E]

/-- A skew operator has trace zero. Identify vectors with covectors using
the given form, so no choice of an orthonormal basis is needed. -/
theorem trace_eq_zero_of_skew {b : E →L[ℝ] E →L[ℝ] ℝ} {T : E →ₗ[ℝ] E}
    (pos : ∀ u, u ≠ 0 → 0 < b u u) (skew : ∀ u w, b w (T u) = -b (T w) u) :
    trace ℝ E T = 0 := by
  have inv := metricFlip_invertible pos
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    (LinearEquiv.ofBijective b.flip.toLinearMap ⟨inv.injective, inv.surjective⟩).trans
      LinearMap.toContinuousLinearMap.symm
  have eq : e.conj T = -Module.Dual.transpose T := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨u, rfl⟩ := e.surjective p
    rw [LinearEquiv.conj_apply]
    change e (T (e.symm (e u))) = _
    rw [e.symm_apply_apply]
    exact LinearMap.ext (skew u)
  have h : trace ℝ E T = -trace ℝ E T := calc
    _ = trace ℝ _ (e.conj T) := (trace_conj' T e).symm
    _ = trace ℝ _ (-(Module.Dual.transpose T)) := congrArg _ eq
    _ = -trace ℝ _ (Module.Dual.transpose T) := map_neg (trace ℝ (Module.Dual ℝ E)) _
    _ = _ := congrArg Neg.neg (trace_transpose' T)
  linarith

theorem ricciContraction_symm (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (v w : E) :
    ricciContraction (christoffel B) x v w = ricciContraction (christoffel B) x w v := by
  have ds := differentiableAt_christoffel (h.mono fun _ hy => hy.2) d
  have sym := h.eventually_nhds.mono fun _ hy => christoffel_symm hy
  have eq (u : E) :
      (curvatureEnd (christoffel B) x v w - curvatureEnd (christoffel B) x w v) u =
        curvatureEnd (christoffel B) x v u w := by
    have b := curvature_bianchi sym ds u w v
    rw [curvature_skew_first _ x v u w, ← sub_eq_add_neg, sub_eq_zero] at b
    rw [LinearMap.sub_apply, ← b, add_sub_cancel_left]
  rw [← sub_eq_zero, ricciContraction, ricciContraction, ← map_sub]
  refine trace_eq_zero_of_skew h.self_of_nhds.2 fun u t => ?_
  rw [eq, eq, h.self_of_nhds.1 t, curvature_skew_last h d]

theorem ricciContraction_polarization (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y)
    (d : ContDiffAt ℝ 2 B x) (v w : E) :
    2 * ricciContraction (christoffel B) x v w =
      ricciContraction (christoffel B) x (v + w) (v + w) -
        ricciContraction (christoffel B) x v v - ricciContraction (christoffel B) x w w := by
  rw [ricciContraction_add_left, ricciContraction_add_right, ricciContraction_add_right,
    ricciContraction_symm h d w v]
  linarith

end Kahler
