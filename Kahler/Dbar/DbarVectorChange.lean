module

public import Kahler.CauchyRiemann
public import Kahler.Dbar.DbarProduct

/-! # Transformation of the antiholomorphic derivative of a vector field

Rows are the differentiated directions and columns the output components.
The direction slot picks up the conjugated Jacobian. The derivative of
the Jacobian in the output slot vanishes by complex differentiability.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian Matrix Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
variable {g U V : (ι → ℂ) → ι → ℂ} {x : ι → ℂ}

def dbarMatrix (U : W → W) (x : W) : Matrix ι ι ℂ :=
  Matrix.of fun i j => dbar (X i) (Y i) (fun y => U y j) x

theorem fderiv_vecMul (dg : DifferentiableAt ℂ g x) (u : W) :
    fderiv ℂ g x u = u ᵥ* jac g x := by
  funext j
  conv_lhs => rw [expand u]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct, jac_apply dg]

theorem differentiableAt_jac_entry (dg : ContDiffAt ℂ 2 g x) (i j : ι) :
    DifferentiableAt ℂ (fun y => jac g y i j) x := by
  have d := (dg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine (differentiableAt_pi.mp (d.clm_apply (differentiableAt_const (X i))) j).congr_of_eventuallyEq ?_
  filter_upwards [dg.eventually (by simp)] with z dz
  exact jac_apply (dz.differentiableAt (by norm_num)) i j

theorem dbarMatrix_change (dg : ContDiffAt ℂ 2 g x)
    (du : DifferentiableAt ℝ U x) (dv : DifferentiableAt ℝ V (g x))
    (he : ∀ᶠ z in 𝓝 x, fderiv ℂ g z (U z) = V (g z)) :
    (jac g x).map conj * dbarMatrix V (g x) = dbarMatrix U x * jac g x := by
  ext i j : 1
  let A (k : ι) (z : W) := jac g z k j
  let B (k : ι) (z : W) := U z k
  have da (k : ι) : DifferentiableAt ℂ (A k) x := differentiableAt_jac_entry dg k j
  have db (k : ι) : DifferentiableAt ℝ (B k) x := differentiableAt_pi.mp du k
  have eq : (fun y => V y j) ∘ g =ᶠ[𝓝 x] fun z => ∑ k, A k z * B k z := by
    filter_upwards [dg.eventually (by simp), he] with z dz ez
    change V (g z) j = _
    rw [← ez, fderiv_vecMul (dz.differentiableAt (by norm_num)), vecMul, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have chain := congrFun ((hol dg).antiholomorphic (differentiableAt_pi.mp dv j)) i
  have split : dbar (X i) (Y i) (fun z => ∑ k, A k z * B k z) x =
      ∑ k, dbar (X i) (Y i) (fun z => A k z * B k z) x := by
    simp only [dbar, fderiv_fun_sum (fun k _ => ((da k).restrictScalars ℝ).fun_mul (db k)),
      _root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine chain.symm.trans ((dbar_congr _ _ eq).trans (split.trans ?_))
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dbar_mul_holomorphic (da k) (db k), mul_comm]
  rfl

theorem dbarMatrix_pushforward (dg : ContDiffAt ℂ 2 g x) (unit : IsUnit (jac g x).det)
    (du : DifferentiableAt ℝ U x) (dv : DifferentiableAt ℝ V (g x))
    (he : ∀ᶠ z in 𝓝 x, fderiv ℂ g z (U z) = V (g z)) :
    dbarMatrix V (g x) = ((jac g x)⁻¹).map conj * (dbarMatrix U x * jac g x) := by
  rw [← dbarMatrix_change dg du dv he, ← Matrix.mul_assoc, ← Matrix.map_mul,
    nonsing_inv_mul _ unit, Matrix.map_one _ (map_zero _) (map_one _), one_mul]

end Kahler.ComplexCoordinates
