module

public import Kahler.ProductGeometry.ProductChristoffel
public import Kahler.ConnectionCurvature
import Kahler.ProductGeometry.ProductMetricRegularity
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Curvature of a scaled metric times a line

The product connection acts only on the horizontal components. Its
curvature endomorphism factors through the horizontal projection, so
tracing over the full space gives precisely the base contraction.
-/

@[expose] public section
namespace Kahler
open Filter Topology LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
local notation "F" => (E × ℝ)

/-- A connection which locally lifts the base connection with zero
vertical component has the same property for its curvature. -/
theorem curvatureEnd_product_of_germ
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {P : F → F →L[ℝ] F →L[ℝ] F} {s : ℝ}
    (d : DifferentiableAt ℝ Γ x) (dp : DifferentiableAt ℝ P (x,s))
    (lift : ∀ᶠ z in 𝓝 (x,s), ∀ v w : F, P z v w = (Γ z.1 v.1 w.1, 0))
    (v w : F) :
    curvatureEnd P (x,s) v w =
      (inl ℝ E ℝ ∘ₗ curvatureEnd Γ x v.1 w.1) ∘ₗ fst ℝ E ℝ := by
  have deriv (u v w : F) :
      fderiv ℝ (fun z => P z v w) (x,s) u =
        (fderiv ℝ (fun y => Γ y v.1 w.1) x u.1, 0) := by
    have germ : (fun z => P z v w) =ᶠ[𝓝 (x,s)]
        fun z => (((fun y => Γ y v.1 w.1) ∘ Prod.fst) z, (0 : ℝ)) :=
      lift.mono fun _ h => h v w
    have dv := (d.clm_apply (differentiableAt_const v.1)).clm_apply (differentiableAt_const w.1)
    rw [germ.fderiv_eq, (dv.comp (x,s) differentiableAt_fst).fderiv_prodMk
      (differentiableAt_const (0 : ℝ)), fderiv_comp _ dv differentiableAt_fst,
      fderiv_fst, fderiv_const_apply]
    rfl
  refine LinearMap.ext fun u => ?_
  change curvatureEnd P (x,s) v w u = (curvatureEnd Γ x v.1 w.1 u.1, 0)
  rw [curvatureEnd_apply _ _ dp, curvatureEnd_apply _ _ d, deriv, deriv]
  simp only [lift.self_of_nhds, Prod.mk_add_mk, Prod.mk_sub_mk, zero_add, sub_zero]

variable [FiniteDimensional ℝ E] {B : E → E →L[ℝ] E →L[ℝ] ℝ} {l : ℝ}

theorem ricciContraction_product (hl : 0 < l)
    (pos : ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v)
    (d : ContDiffAt ℝ 2 B x) (s : ℝ) (v w : F) :
    ricciContraction (christoffel (fun z : F => productMetricForm l (B z.1))) (x,s) v w =
      ricciContraction (christoffel B) x v.1 w.1 := by
  let G (z : F) := productMetricForm l (B z.1)
  have near : ∀ᶠ z in 𝓝 (x,s), ∀ v : E, v ≠ 0 → 0 < B z.1 v v :=
    (continuousAt_fst (p := (x,s))).tendsto.eventually pos
  have reg : ContDiffAt ℝ 2 G (x,s) :=
    (contDiff_productMetricForm (V := E) l 2).contDiffAt.comp (x,s) (d.comp (x,s) contDiffAt_fst)
  have dg := differentiableAt_christoffel
    (near.mono fun _ h => productMetricForm_pos hl h) reg
  have lift : ∀ᶠ z in 𝓝 (x,s), ∀ a b : F,
      christoffel G z a b = (christoffel B z.1 a.1 b.1, 0) := by
    filter_upwards [near, (continuousAt_fst (p := (x,s))).tendsto.eventually
      (d.eventually (by simp))]
      with z hp hz
    exact christoffel_product hl hp (hz.differentiableAt (by norm_num)) z.2
  rw [ricciContraction, curvatureEnd_product_of_germ (differentiableAt_christoffel pos d)
    dg lift, trace_comp_comm', ← comp_assoc, fst_comp_inl, id_comp]
  rfl

end Kahler
