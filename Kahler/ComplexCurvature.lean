module

public import Kahler.ConnectionCurvature
public import Kahler.MetricChristoffel

/-! # Curvature and a parallel constant complex structure

The endomorphism R(u,v) commutes with J. The pair symmetry then
gives R(Ju,Jv) = R(u,v), so simultaneous application of J to the two
free slots of Ricci only conjugates the traced endomorphism.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E} (J : E →L[ℝ] E)

theorem curvatureEnd_parallel (d : DifferentiableAt ℝ Γ x)
    (lin : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u (J v) = J (Γ y u v)) (u v w : E) :
    curvatureEnd Γ x v (J w) u = J (curvatureEnd Γ x v w u) := by
  have deriv (a b : E) :
      fderiv ℝ (fun y => Γ y a (J b)) x = J.comp (fderiv ℝ (fun y => Γ y a b) x) := by
    have e : (fun y => Γ y a (J b)) =ᶠ[𝓝 x] J ∘ (fun y => Γ y a b) :=
      lin.mono fun _ h => h a b
    have df := (d.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
    rw [e.fderiv_eq, fderiv_comp _ J.differentiableAt df, J.fderiv]
  rw [curvatureEnd_apply _ _ d, curvatureEnd_apply _ _ d, deriv, deriv]
  simp only [ContinuousLinearMap.comp_apply, lin.self_of_nhds, map_sub, map_add]

theorem ricciContraction_invariant {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (jj : ∀ v, J (J v) = -v) (metric : IsMetricAt B x)
    (iso : ∀ u v, B x (J u) (J v) = B x u v)
    (d : DifferentiableAt ℝ Γ x)
    (lin : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u (J v) = J (Γ y u v))
    (pair : ∀ u v w t, B x (curvatureEnd Γ x v w u) t = B x (curvatureEnd Γ x t u w) v)
    (v w : E) : ricciContraction Γ x (J v) (J w) = ricciContraction Γ x v w := by
  have comm := curvatureEnd_parallel J d lin
  have inv (u a : E) : curvatureEnd Γ x (J v) a (J u) = curvatureEnd Γ x v a u := by
    refine metric.eq_of_pair fun b => ?_
    rw [metric.1, pair (J u), comm, iso, metric.1 b, pair u]
  let e : E ≃ₗ[ℝ] E :=
    { J.toLinearMap with
      invFun := fun u => -(J u)
      left_inv := fun u => by change -(J (J u)) = u; rw [jj, neg_neg]
      right_inv := fun u => by change J (-J u) = u; rw [map_neg, jj, neg_neg] }
  rw [ricciContraction, ricciContraction, ← LinearMap.trace_conj' (curvatureEnd Γ x v w) e]
  congr 1
  refine LinearMap.ext fun u => ?_
  obtain ⟨a,rfl⟩ := e.surjective u
  rw [LinearEquiv.conj_apply]
  change _ = e (curvatureEnd Γ x v w (e.symm (e a)))
  rw [e.symm_apply_apply]
  change curvatureEnd Γ x (J v) (J w) (J a) = J (curvatureEnd Γ x v w a)
  rw [inv, comm]

end Kahler
