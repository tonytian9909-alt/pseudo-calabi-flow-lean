module

public import Kahler.MatrixDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-! # Mixed derivatives of a matrix inverse

Work in a fixed frame with the real differential. The parameter c is
−i for ∂ and i for ∂̄. Diagonalization at the base point does not
discard any off-diagonal derivatives.
-/

@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {E ι 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {x : E} {m n : WithTop ℕ∞}

section Entries
variable [RCLike 𝕜] {g : E → Matrix ι ι 𝕜}

theorem contDiffAt_entries :
    ContDiffAt ℝ n g x ↔ ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x := by
  let e : (ι → ι → 𝕜) ≃L[ℝ] Matrix ι ι 𝕜 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  rw [← e.symm.comp_contDiffAt_iff, contDiffAt_pi]
  exact forall_congr' fun _ => contDiffAt_pi

omit [Fintype ι] in
theorem entry_fderiv (hg : DifferentiableAt ℝ g x) (i j : ι) (v : E) :
    fderiv ℝ (fun y => g y i j) x v = fderiv ℝ g x v i j := by
  exact DFunLike.congr_fun ((entry (𝕜 := 𝕜) i j).hasFDerivAt.comp x hg.hasFDerivAt).fderiv v

variable [DecidableEq ι]

theorem contDiff_inv (hg : ContDiffAt ℝ n g x) (hu : IsUnit (g x).det) :
    ContDiffAt ℝ n (fun y => (g y)⁻¹) x := by
  let u := ((isUnit_iff_isUnit_det _).mpr hu).unit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ u).comp x hg

theorem inverse_differentiableAt (hg : DifferentiableAt ℝ g x) (hu : IsUnit (g x).det) :
    DifferentiableAt ℝ (fun y => (g y)⁻¹) x := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact hg.inverse ((Matrix.isUnit_iff_isUnit_det _).mpr hu)

theorem inverse_fderiv (hg : DifferentiableAt ℝ g x) (hu : IsUnit (g x).det) (v : E) :
    fderiv ℝ (fun y => (g y)⁻¹) x v = -((g x)⁻¹ * fderiv ℝ g x v * (g x)⁻¹) := by
  let u := ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp x hg.hasFDerivAt
  have eq : Ring.inverse (g x) = (↑u⁻¹ : Matrix ι ι 𝕜) := Ring.inverse_unit u
  rw [eq]
  exact DFunLike.congr_fun h.fderiv v
end Entries

variable {g f : E → Matrix ι ι ℂ} (X Y : E) (c : ℂ)

/-- Complex linear combination of two real directional derivatives. -/
def direction (g : E → Matrix ι ι ℂ) (x : E) :=
  (2:ℂ)⁻¹ • (fderiv ℝ g x X + c • fderiv ℝ g x Y)

omit [Fintype ι] in
theorem direction_congr (h : g =ᶠ[𝓝 x] f) :
    direction X Y c g x = direction X Y c f x := by
  rw [direction, direction, h.fderiv_eq]

theorem contDiff_direction (hg : ContDiffAt ℝ n g x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (direction X Y c g) x := by
  have h := hg.fderiv_right hm
  exact ((h.clm_apply (contDiffAt_const (c := X))).add
    ((h.clm_apply (contDiffAt_const (c := Y))).const_smul c)).const_smul (2:ℂ)⁻¹

omit [Fintype ι] in
theorem direction_neg :
    direction X Y c (fun y => -g y) x = -direction X Y c g x := by
  change direction X Y c (-g) x = _
  unfold direction
  rw [fderiv_neg]
  change (2:ℂ)⁻¹ • (-(fderiv ℝ g x X) + c • -(fderiv ℝ g x Y)) = _
  rw [smul_neg, ← neg_add, smul_neg]

omit [Fintype ι] in
theorem direction_add (U V : E) (c : ℂ)
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    direction U V c (fun y => g y + f y) x =
      direction U V c g x + direction U V c f x := by
  have h (v : E) : fderiv ℝ (fun y => g y + f y) x v = fderiv ℝ g x v + fderiv ℝ f x v :=
    DFunLike.congr_fun (hg.hasFDerivAt.add hf.hasFDerivAt).fderiv v
  simp only [direction, h, smul_add]
  abel

omit [Fintype ι] in
theorem direction_sub
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ f x) :
    direction X Y c (fun y => g y - f y) x =
      direction X Y c g x - direction X Y c f x := by
  have H (v : E) : fderiv ℝ (fun y => g y - f y) x v = fderiv ℝ g x v - fderiv ℝ f x v :=
    DFunLike.congr_fun (fderiv_fun_sub hg hh) v
  simp only [direction, H, smul_sub, smul_add]
  abel

variable [DecidableEq ι]

theorem direction_mul (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    direction X Y c (fun y => g y * f y) x =
      direction X Y c g x * f x + g x * direction X Y c f x := by
  have h (v : E) : fderiv ℝ (fun y => g y * f y) x v =
      g x * fderiv ℝ f x v + fderiv ℝ g x v * f x :=
    DFunLike.congr_fun (hg.hasFDerivAt.mul' hf.hasFDerivAt).fderiv v
  simp only [direction, h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

theorem direction_inv (hg : DifferentiableAt ℝ g x) (hu : IsUnit (g x).det) :
    direction X Y c (fun y => (g y)⁻¹) x =
      -((g x)⁻¹ * direction X Y c g x * (g x)⁻¹) := by
  simp only [direction, inverse_fderiv hg hu, smul_neg, ← neg_add, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, smul_add]

/-- The first derivative formula can be differentiated locally, with
invertibility assumed only at the point of interest. -/
theorem mixed_inverse (U V : E) (d : ℂ)
    (hg : ContDiffAt ℝ 2 g x) (hu : IsUnit (g x).det) :
    let W := (g x)⁻¹
    let A := direction X Y c g x
    let B := direction U V d g x
    let H := direction X Y c (direction U V d g) x
    direction X Y c (direction U V d (fun y => (g y)⁻¹)) x =
      W*A*W*B*W + W*B*W*A*W - W*H*W := by
  dsimp only
  have openUnits : ∀ᶠ y in 𝓝 x, IsUnit (g y) :=
    hg.continuousAt.eventually (Units.isOpen.mem_nhds ((isUnit_iff_isUnit_det _).mpr hu))
  have eq : direction U V d (fun y => (g y)⁻¹) =ᶠ[𝓝 x]
      (fun y => -((g y)⁻¹ * direction U V d g y * (g y)⁻¹)) := by
    filter_upwards [hg.eventually (by simp), openUnits] with y hy hunit
    exact direction_inv U V d (hy.differentiableAt (by norm_num))
      ((isUnit_iff_isUnit_det _).mp hunit)
  have dg := hg.differentiableAt (by norm_num)
  have hi := inverse_differentiableAt dg hu
  have hd := (contDiff_direction U V d hg (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [direction_congr X Y c eq, direction_neg, direction_mul X Y c (hi.fun_mul hd) hi,
    direction_mul X Y c hi hd, direction_inv X Y c dg hu]
  simp only [add_mul, neg_mul, mul_neg, mul_assoc]
  abel

end Kahler.MatrixCalculus
