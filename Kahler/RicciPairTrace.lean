module

public import Kahler.ConnectionCurvature
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! # Contracting curvature in two complex-related directions

For a symmetric connection preserving a constant complex structure,
the two curvature endomorphisms have opposite quadratic terms. This
cancellation takes place before tracing and uses no metric.
-/
@[expose] public section
namespace Kahler
open Filter LinearMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}

theorem curvatureEnd_add_complex (J : E →L[ℝ] E) (jj : ∀ v, J (J v) = -v)
    (ds : DifferentiableAt ℝ Γ x)
    (sym : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u v = Γ y v u)
    (lin : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u (J v) = J (Γ y u v)) (v w : E) :
    curvatureEnd Γ x v w + curvatureEnd Γ x (J v) (J w) =
      -((fderiv ℝ Γ x v w).toLinearMap + (fderiv ℝ Γ x (J v) (J w)).toLinearMap) := by
  have pair (a b : E) : (fun y => Γ y (J a) (J b)) =ᶠ[𝓝 x] fun y => -Γ y a b := by
    filter_upwards [sym, lin] with y s l
    rw [l, s (J a) b, l, jj, s b a]
  have swap (a b : E) : (fun y => Γ y a b) =ᶠ[𝓝 x] fun y => Γ y b a :=
    sym.mono fun _ s => s a b
  refine LinearMap.ext fun u => ?_
  have quad : Γ x (J v) (Γ x u (J w)) = -Γ x v (Γ x u w) := by
    rw [lin.self_of_nhds u w, (pair v (Γ x u w)).eq_of_nhds]
  rw [LinearMap.add_apply, curvatureEnd_apply v w ds, curvatureEnd_apply (J v) (J w) ds,
    (pair v w).fderiv_eq, fderiv_fun_neg, (pair v w).eq_of_nhds, map_neg, quad,
    (swap u w).fderiv_eq, (swap u (J w)).fderiv_eq, derivative_connection_apply w u ds,
    derivative_connection_apply (J w) u ds, LinearMap.neg_apply, LinearMap.add_apply]
  simp only [neg_apply, ContinuousLinearMap.coe_coe]
  abel

variable [FiniteDimensional ℝ E]

/-- Trace commutes with differentiation for fields of endomorphisms. -/
theorem fderiv_trace_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : F → E →L[ℝ] E} {x : F} (ha : DifferentiableAt ℝ A x) (u : F) :
    fderiv ℝ (fun y => trace ℝ E (A y).toLinearMap) x u =
      trace ℝ E (fderiv ℝ A x u).toLinearMap := by
  let tr := ((trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  exact DFunLike.congr_fun (tr.hasFDerivAt.comp x ha.hasFDerivAt).fderiv u

theorem ricciContraction_add_complex (J : E →L[ℝ] E) (jj : ∀ v, J (J v) = -v)
    (ds : DifferentiableAt ℝ Γ x)
    (sym : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u v = Γ y v u)
    (lin : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u (J v) = J (Γ y u v)) (v : E) :
    ricciContraction Γ x v v + ricciContraction Γ x (J v) (J v) =
      -(fderiv ℝ (fun y => trace ℝ E (Γ y v).toLinearMap) x v +
        fderiv ℝ (fun y => trace ℝ E (Γ y (J v)).toLinearMap) x (J v)) := by
  have tr (u : E) : fderiv ℝ (fun y => trace ℝ E (Γ y u).toLinearMap) x u =
      trace ℝ E (fderiv ℝ Γ x u u).toLinearMap := by
    rw [fderiv_trace_clm (ds.clm_apply (differentiableAt_const u)),
      fderiv_clm_apply ds (differentiableAt_const u)]
    simp
  rw [ricciContraction, ricciContraction, ← map_add, curvatureEnd_add_complex J jj ds sym lin,
    map_neg, map_add, tr, tr]

end Kahler
