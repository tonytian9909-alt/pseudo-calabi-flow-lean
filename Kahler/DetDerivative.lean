module

public import Kahler.MatrixInverse
import Kahler.WedgeVolume

/-! # Jacobi's formula along real matrix curves

Differentiating the Leibniz formula gives the same coefficient for a
real curve and the affine line with the same value and velocity. At the
identity the first variation on that line is the trace. Left multiplication
by a fixed inverse reduces the general case to the identity.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix Finset
open scoped Matrix.Norms.Operator

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private def variation (A D : Matrix ι ι 𝕜) : 𝕜 :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
    ∑ i, (∏ j ∈ univ.erase i, A (σ j) j) * D (σ i) i

private theorem of_entries {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra 𝕂 𝕜]
    {f : 𝕂 → Matrix ι ι 𝕜} {d : Matrix ι ι 𝕜} {x : 𝕂}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (d i j) x) :
    HasDerivAt (fun t => (f t).det) (variation (f x) d) x := by
  have D := HasDerivAt.fun_sum (u := univ) (fun (σ : Equiv.Perm ι) _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h (σ i) i)).const_mul
      ((Equiv.Perm.sign σ : ℤ) : 𝕜))
  simpa only [variation, Matrix.det_apply', smul_eq_mul] using D

private theorem variation_one (D : Matrix ι ι 𝕜) : variation 1 D = D.trace := by
  have h := of_entries (f := fun t : 𝕜 => 1 + t • D) (d := D) (x := (0 : 𝕜)) (by
    intro i j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      (((hasDerivAt_id' (0 : 𝕜)).mul_const (D i j)).const_add ((1 : Matrix ι ι 𝕜) i j)))
  rw [zero_smul, add_zero] at h
  have h' : HasDerivAt (fun t : 𝕜 => (1 + t • D).det) D.trace 0 := by
    simpa only [diagonal_one, Finset.prod_const_one, one_mul, Matrix.trace, Matrix.diag_apply]
      using Wedge.det_variation (fun _ => 1) D
  exact h.unique h'

/-- Jacobi's formula for real or complex matrices, invertible at the base point. -/
theorem det_hasDerivAt {g : ℝ → Matrix ι ι 𝕜} {g' : Matrix ι ι 𝕜} {s : ℝ}
    (hg : HasDerivAt g g' s) (hu : IsUnit (g s).det) :
    HasDerivAt (fun t => (g t).det) ((g s).det * ((g s)⁻¹ * g').trace) s := by
  have h := of_entries (f := fun t => (g s)⁻¹ * g t) (d := (g s)⁻¹ * g') (x := s)
    (entry_hasDerivAt (hg.const_mul (g s)⁻¹))
  rw [nonsing_inv_mul _ hu, variation_one] at h
  apply (h.const_mul (g s).det).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [← Matrix.det_mul, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → Matrix ι ι 𝕜} {x : E} {n : WithTop ℕ∞}

theorem contDiffAt_det (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => contDiffAt_entries.mp hg (σ i) i)

/-- Jacobi's formula without a choice of log branch. -/
theorem det_fderiv (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det) (v : E) :
    fderiv ℝ (fun y => (g y).det) x v = (g x).det * ((g x)⁻¹ * fderiv ℝ g x v).trace := by
  let line (s : ℝ) := x + s • v
  have h₀ : line 0 = x := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  rw [← h₀] at hg hu ⊢
  have hd := (contDiffAt_det hg).differentiableAt one_ne_zero
  exact (hd.hasFDerivAt.comp_hasDerivAt 0 hl).unique
    (det_hasDerivAt ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl) hu)

end Kahler.MatrixCalculus
