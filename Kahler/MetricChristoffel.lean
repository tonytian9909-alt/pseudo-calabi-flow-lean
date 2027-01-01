module

public import Kahler.Christoffel
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! # Symmetry and metric compatibility of the Christoffel symbols

Only the first derivative of the metric enters. Symmetry of its derivative
in the two metric slots follows from symmetry on a neighborhood.
-/
@[expose] public section
namespace Kahler
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsMetricAt (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : Prop :=
  (∀ u v, B x u v = B x v u) ∧ ∀ v, v ≠ 0 → 0 < B x v v

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem IsMetricAt.eq_of_pair (h : IsMetricAt B x) {u v : E}
    (e : ∀ w, B x w u = B x w v) : u = v := by
  by_contra ne
  apply (h.2 (u-v) (sub_ne_zero.mpr ne)).ne'
  rw [map_sub, e, sub_self]

theorem fderiv_metric_symm (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y)
    (d : DifferentiableAt ℝ B x) (w u v : E) :
    fderiv ℝ B x w u v = fderiv ℝ B x w v u := by
  have eq : (fun y => B y u v) =ᶠ[𝓝 x] fun y => B y v u :=
    h.mono fun _ hy => hy.1 u v
  have apply (a b : E) : fderiv ℝ (fun y => B y a b) x w = fderiv ℝ B x w a b := by
    rw [fderiv_clm_apply (d.clm_apply (differentiableAt_const a)) (differentiableAt_const b),
      fderiv_clm_apply d (differentiableAt_const a)]
    simp
  rw [← apply u v, ← apply v u, eq.fderiv_eq]

variable [FiniteDimensional ℝ E]

theorem christoffel_symm (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (u v : E) :
    christoffel B x u v = christoffel B x v u := by
  have m := h.self_of_nhds
  apply m.eq_of_pair
  intro w
  rw [christoffel_pair m.2, christoffel_pair m.2, add_comm]
  by_cases d : DifferentiableAt ℝ B x
  · rw [fderiv_metric_symm h d w u v]
  · simp [fderiv_zero_of_not_differentiableAt d]

theorem christoffel_compatible (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y)
    (d : DifferentiableAt ℝ B x) (v u w : E) :
    fderiv ℝ B x v u w = B x (christoffel B x v u) w + B x u (christoffel B x v w) := by
  have m := h.self_of_nhds
  rw [m.1 _ w, christoffel_pair m.2, christoffel_pair m.2,
    fderiv_metric_symm h d v u w, fderiv_metric_symm h d u v w, fderiv_metric_symm h d w v u]
  ring

end Kahler
