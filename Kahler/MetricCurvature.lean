module

public import Kahler.MetricChristoffel
public import Kahler.ConnectionCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Curvature symmetries in a coordinate frame

We write `curvatureEnd Γ x v w u` for R(u,v)w. The first Bianchi identity
only uses symmetry of the connection. For the metric connection, twice
differentiating the metric on constant vectors gives skew symmetry in the
last pair of slots. Pair exchange then follows algebraically.
-/
@[expose] public section
namespace Kahler
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}

theorem curvature_skew_first (Γ : E → E →L[ℝ] E →L[ℝ] E) (x u v w : E) :
    curvatureEnd Γ x v w u = -curvatureEnd Γ x u w v :=
  (neg_sub _ _).symm

theorem curvature_bianchi (h : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u v = Γ y v u)
    (d : DifferentiableAt ℝ Γ x) (u v w : E) :
    curvatureEnd Γ x v w u + curvatureEnd Γ x w u v + curvatureEnd Γ x u v w = 0 := by
  have eq (a b : E) : fderiv ℝ (fun y => Γ y a b) x = fderiv ℝ (fun y => Γ y b a) x :=
    (show (fun y => Γ y a b) =ᶠ[𝓝 x] fun y => Γ y b a from h.mono fun _ hy => hy a b).fderiv_eq
  have s := h.self_of_nhds
  rw [curvatureEnd_apply _ _ d, curvatureEnd_apply _ _ d, curvatureEnd_apply _ _ d,
    eq v w, eq w u, eq u v, s v w, s w u, s u v]
  abel

private theorem mixed_metric_symm (d : ContDiffAt ℝ 2 B x) (u v w t : E) :
    fderiv ℝ (fun y => fderiv ℝ B y v w t) x u =
      fderiv ℝ (fun y => fderiv ℝ B y u w t) x v := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have d1 := (d.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eval (a b : E) : fderiv ℝ (fun y => fderiv ℝ B y b w t) x a =
      fderiv ℝ (fderiv ℝ B) x a b w t := by
    have dv := d1.clm_apply (differentiableAt_const b)
    rw [fderiv_clm_apply (dv.clm_apply (differentiableAt_const w)) (differentiableAt_const t),
      fderiv_clm_apply dv (differentiableAt_const w), fderiv_clm_apply d1 (differentiableAt_const b)]
    simp
  rw [eval, eval, d.isSymmSndFDerivAt (by simp) u v]

variable [FiniteDimensional ℝ E]

private theorem metric_second (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (u v w t : E) :
    fderiv ℝ (fun y => fderiv ℝ B y v w t) x u =
      (B x (christoffel B x u t) (christoffel B x v w) +
        B x t (fderiv ℝ (fun y => christoffel B y v w) x u +
          christoffel B x u (christoffel B x v w))) +
      (B x (christoffel B x u w) (christoffel B x v t) +
        B x w (fderiv ℝ (fun y => christoffel B y v t) x u +
          christoffel B x u (christoffel B x v t))) := by
  let G := christoffel B
  have dg : DifferentiableAt ℝ G x := differentiableAt_christoffel (h.mono fun _ hy => hy.2) d
  have db := d.differentiableAt (by norm_num)
  let pair (a b : E) (y : E) := B y a (G y v b)
  have reg (a b : E) : DifferentiableAt ℝ (pair a b) x :=
    (db.clm_apply (differentiableAt_const a)).clm_apply
      ((dg.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const b))
  have deriv (a b : E) : fderiv ℝ (pair a b) x u =
      B x (G x u a) (G x v b) +
      B x a (fderiv ℝ (fun y => G y v b) x u + G x u (G x v b)) := by
    unfold pair
    rw [fderiv_clm_apply (db.clm_apply (differentiableAt_const a))
        ((dg.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const b)),
      fderiv_clm_apply db (differentiableAt_const a)]
    simp
    rw [christoffel_compatible h db u a]
    unfold G
    abel
  have eq : (fun y => fderiv ℝ B y v w t) =ᶠ[𝓝 x] fun y => pair t w y + pair w t y := by
    filter_upwards [h.eventually_nhds, d.eventually (by simp)] with y hy dy
    rw [christoffel_compatible hy (dy.differentiableAt (by norm_num)), hy.self_of_nhds.1 _ t]
  rw [eq.fderiv_eq, fderiv_fun_add (reg _ _) (reg _ _)]
  exact congrArg₂ (· + ·) (deriv t w) (deriv w t)

theorem curvature_skew_last (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (u v w t : E) :
    B x (curvatureEnd (christoffel B) x v w u) t =
      -B x (curvatureEnd (christoffel B) x v t u) w := by
  have dg := differentiableAt_christoffel (h.mono fun _ hy => hy.2) d
  have m := h.self_of_nhds
  have e := mixed_metric_symm d u v w t
  rw [metric_second h d, metric_second h d,
    m.1 (christoffel B x v t) (christoffel B x u w),
    m.1 (christoffel B x v w) (christoffel B x u t)] at e
  rw [m.1 _ t, m.1 _ w, curvatureEnd_apply _ _ dg, curvatureEnd_apply _ _ dg,
    map_sub, map_sub]
  linarith only [e]

private theorem swap_of_bianchi {T : Type*} (R : T → T → T → T → ℝ)
    (first : ∀ u v w t, R u v w t = -R v u w t)
    (last : ∀ u v w t, R u v w t = -R u v t w)
    (cyc : ∀ u v w t, R u v w t + R v w u t + R w u v t = 0)
    (u v w t : T) : R u v w t = R w t u v := by
  have h₁ := cyc u v w t
  have h₂ := cyc u v t w
  have h₃ := cyc w t u v
  have h₄ := cyc w t v u
  rw [last u v t w] at h₂
  rw [last t u w v, first u w t v, last w u t v] at h₃
  rw [last w t v u, first t v w u, last v t w u, last v w t u] at h₄
  linarith only [h₁, h₂, h₃, h₄]

theorem curvature_pair_swap (h : ∀ᶠ y in 𝓝 x, IsMetricAt B y) (d : ContDiffAt ℝ 2 B x)
    (u v w t : E) :
    B x (curvatureEnd (christoffel B) x v w u) t =
      B x (curvatureEnd (christoffel B) x t u w) v := by
  have sym := h.eventually_nhds.mono fun _ hy => christoffel_symm hy
  have dg := differentiableAt_christoffel (h.mono fun _ hy => hy.2) d
  refine swap_of_bianchi (fun a b c e => B x (curvatureEnd (christoffel B) x b c a) e)
    ?_ (curvature_skew_last h d) ?_ u v w t
  · intro a b c e
    rw [h.self_of_nhds.1 _ e, h.self_of_nhds.1 _ e, curvature_skew_first, map_neg]
  · intro a b c e
    have s := h.self_of_nhds.1
    rw [s _ e, s _ e, s _ e, ← map_add, ← map_add, curvature_bianchi sym dg, map_zero]

end Kahler
