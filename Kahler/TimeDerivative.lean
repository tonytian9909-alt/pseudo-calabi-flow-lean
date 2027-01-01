module

public import Kahler.ComplexHessian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Taking the spatial derivative of a local velocity equation

The time derivative need only be prescribed at one time, on a
neighborhood of the spatial point. Symmetry of the second real
Fréchet derivative justifies differentiating the equation in space.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {t : ℝ} {x : E}

/-- The prescribed velocity is the time component of the joint derivative
as a spatial germ. -/
theorem velocity_germ {f : ℝ → E → V} {v : E → V}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => f r y) (v y) t) :
    v =ᶠ[𝓝 x] fun y => fderiv ℝ (Function.uncurry f) (t,y) (1,0) := by
  have hx : ContinuousAt (fun y : E => (t,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hv, hx.eventually (hf.eventually (by simp))] with y hy hr
  have h := (hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  exact hy.unique h

/-- At a fixed time the velocity inherits all but one derivative of
the joint map. Only the spatial germ of the velocity equation is needed. -/
theorem contDiffAt_velocity {f : ℝ → E → V} {v : E → V} {m k : WithTop ℕ∞}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (t,x)) (hk : m + 1 ≤ k)
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => f r y) (v y) t) :
    ContDiffAt ℝ m v x := by
  have hx : ContDiffAt ℝ m (fun y : E => (t,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hd := (hf.fderiv_right hk).comp x hx
  have reg : ContDiffAt ℝ m (fun y => fderiv ℝ (Function.uncurry f) (t,y) (1,0)) x :=
    hd.clm_apply contDiffAt_const
  refine reg.congr_of_eventuallyEq ?_
  have h₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ k from le_add_self.trans hk)
  exact velocity_germ h₁ hv

theorem hasDerivAt_spatial {f : ℝ → E → V} {v : E → V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => f r y) (v y) t) (X : E) :
    HasDerivAt (fun r => fderiv ℝ (f r) x X) (fderiv ℝ v x X) t := by
  let F := Function.uncurry f
  have ht : ContinuousAt (fun r : ℝ => (r,x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have e₁ : (fun r => fderiv ℝ (f r) x X) =ᶠ[𝓝 t]
      (fun r => fderiv ℝ F (r,x) (0,X)) := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with r hr
    have hd := (hr.differentiableAt (by norm_num)).hasFDerivAt
    exact DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_right r x)).fderiv X
  have e₂ : v =ᶠ[𝓝 x] fun y => fderiv ℝ F (t,y) (1,0) :=
    velocity_germ (hf.of_le (by norm_num)) hv
  have d : DifferentiableAt ℝ (fderiv ℝ F) (t,x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dl := d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have dr := d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have e₃ : fderiv ℝ v x X = fderiv ℝ (fderiv ℝ F) (t,x) (0,X) (1,0) := by
    rw [e₂.fderiv_eq]
    change fderiv ℝ (fun y => ((fderiv ℝ F) ∘ fun z => (t,z)) y (1,0)) x X = _
    rw [fderiv_clm_apply dr.differentiableAt (differentiableAt_const _), dr.fderiv]
    simp
  have sym : IsSymmSndFDerivAt ℝ F (t,x) := hf.isSymmSndFDerivAt (by simp)
  rw [e₃, sym (0,X) (1,0)]
  apply HasDerivAt.congr_of_eventuallyEq _ e₁
  simpa only [map_zero, add_zero, Function.comp_apply] using
    dl.clm_apply (hasDerivAt_const t (0,X))

theorem ComplexHessian.hasDerivAt_dz {f : ℝ → E → ℂ} {v : E → ℂ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => f r y) (v y) t) (X Y : E) :
    HasDerivAt (fun r => ComplexHessian.dz X Y (f r) x) (ComplexHessian.dz X Y v x) t :=
  ((hasDerivAt_spatial hf hv X).sub
    ((hasDerivAt_spatial hf hv Y).const_mul Complex.I)).div_const 2

end Kahler
