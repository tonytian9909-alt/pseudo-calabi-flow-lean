module

public import Kahler.Parabolic.SpatialDifferenceQuotient
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # Joint continuity of translates and signed spatial quotients -/
@[expose] public section
namespace Kahler.Spatial
open Set

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set T} {U V : Set E} {v : E} {ρ : ℝ}

omit [NormedSpace ℝ E] in
theorem continuous_shift {F : Type*} [TopologicalSpace F]
    {f : T → E → F} (h : ContinuousOn (Function.uncurry f) (I ×ˢ U))
    (d : E) (maps : ∀ x ∈ V, x + d ∈ U) :
    ContinuousOn (Function.uncurry fun t x => f t (x+d)) (I ×ˢ V) :=
  h.comp (s := I ×ˢ V) (f := fun y : T × E => (y.1, y.2+d))
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (fun _ hy => ⟨hy.1, maps _ hy.2⟩)

theorem continuous_quotient {u : T → E → ℝ} (h : ContinuousOn (Function.uncurry u) (I ×ˢ U))
    (sub : V ⊆ U) (maps : ∀ x ∈ V, x + ρ • v ∈ U) :
    ContinuousOn (Function.uncurry fun t => quotient (u t) v ρ) (I ×ˢ V) :=
  continuousOn_const.mul ((continuous_shift h _ maps).sub (h.mono (prod_mono Subset.rfl sub)))

open scoped Topology

/-- This identity is pointwise, with no spatial C² hypothesis on a larger set. -/
theorem hessian_quotient {u : E → ℝ} {x : E}
    (h : ContDiffAt ℝ 2 u x) (k : ContDiffAt ℝ 2 u (x + ρ • v)) :
    fderiv ℝ (fderiv ℝ (quotient u v ρ)) x =
      ρ⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + ρ • v) - fderiv ℝ (fderiv ℝ u) x) := by
  have shift : ContDiffAt ℝ 2 (fun y => u (y + ρ • v)) x :=
    k.comp x (contDiffAt_id.add contDiffAt_const)
  have eq : fderiv ℝ (quotient u v ρ) =ᶠ[𝓝 x]
      fun y => ρ⁻¹ • (fderiv ℝ u (y + ρ • v) - fderiv ℝ u y) := by
    filter_upwards [h.eventually (by norm_num), shift.eventually (by norm_num)] with y hy ky
    have a := hy.differentiableAt (by norm_num)
    have b := ky.differentiableAt (by norm_num)
    unfold quotient
    rw [fderiv_const_mul (b.fun_sub a), fderiv_fun_sub b a, fderiv_comp_add_right]
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : DifferentiableAt ℝ (fun y => fderiv ℝ u (y + ρ • v)) x :=
    ((k.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp x
      (differentiableAt_id.add_const _)
  rw [eq.fderiv_eq, fderiv_fun_const_smul (e.fun_sub d), fderiv_fun_sub e d,
    fderiv_comp_add_right]

/-- A fixed quotient inherits joint continuity from the full real Hessian.
No uniform bound on the quotient's Hessian as the step tends to zero is asserted. -/
theorem continuous_hessian_quotient {u : T → E → ℝ}
    (h : ContinuousOn (Function.uncurry fun t => fderiv ℝ (fderiv ℝ (u t))) (I ×ˢ U))
    (reg : ∀ t ∈ I, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (sub : V ⊆ U) (maps : ∀ x ∈ V, x + ρ • v ∈ U) :
    ContinuousOn (Function.uncurry fun t => fderiv ℝ (fderiv ℝ (quotient (u t) v ρ)))
      (I ×ˢ V) :=
  ((continuousOn_const (c := ρ⁻¹)).smul ((continuous_shift h _ maps).sub
    (h.mono (prod_mono Subset.rfl sub)))).congr fun _ hz =>
      hessian_quotient (reg _ hz.1 _ (sub hz.2)) (reg _ hz.1 _ (maps _ hz.2))

end Kahler.Spatial
