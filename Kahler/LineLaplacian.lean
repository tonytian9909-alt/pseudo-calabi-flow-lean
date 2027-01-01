module

public import Kahler.UpperClassical
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Kahler.Bochner
import Mathlib.Tactic.Linarith

/-! # Complex Hessians on affine lines

A line in direction v evaluates the complex Hessian on the conjugate
vector in the row convention for the Jacobian. The real plane Laplacian
on the parameter space has a factor of four.
-/
@[expose] public section
namespace Kahler
open ComplexHessian InnerProductSpace Laplacian Matrix Filter
open PotentialChart (complexify)
open scoped ComplexOrder Topology

/-- The real plane Laplacian of a translated squared distance. -/
theorem laplacian_norm_sq_add (x : ℂ) : Δ (fun z : ℂ => ‖x + z‖ ^ 2) 0 = 4 := by
  have h : ContDiffAt ℝ 2 (fun z : ℂ => x + z) 0 := contDiffAt_const.add contDiffAt_id
  have d : fderiv ℝ (fun z : ℂ => x + z) = fun _ => ContinuousLinearMap.id ℝ ℂ := by
    funext z
    exact ((hasFDerivAt_id z).const_add x).fderiv
  have e : Δ (fun z : ℂ => x + z) 0 = 0 := by
    simp [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,d]
  have q := Local.laplacian_norm_sq Complex.orthonormalBasisOneI h
  rw [Local.lap,e,d] at q
  norm_num [Fin.sum_univ_two] at q
  linarith only [q]

namespace ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : (ι → ℂ) → ℝ} {x : ι → ℂ}

/-- The Hermitian quadratic form as a quarter of the real Laplacian.
No nonvanishing or normalization of the direction is assumed. -/
theorem gram_quadratic_line (hu : ContDiffAt ℝ 2 u x) (v : ι → ℂ) :
    star v ⬝ᵥ (gram X Y (complexify u) x *ᵥ v) =
      ((Δ (fun z : ℂ => u (x + z • star v)) 0 / 4 : ℝ) : ℂ) := by
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · have eq (z : ℂ) : x + z • star v = x := Subsingleton.elim _ _
    simp [eq,dotProduct]
  obtain ⟨i⟩ := nonempty
  let f (z : ℂ) := x + z • star v
  have center : f 0 = x := by simp [f]
  have smooth : ContDiffAt ℝ 2 f 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have d (y t : ℂ) : fderiv ℝ f y t = t • star v := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) y).smul_const (star v)).const_add x
    rw [show fderiv ℝ f y = _ from h.fderiv]
    rfl
  let c : HolomorphicChange X Y (fun _ => (1 : ℂ)) (fun _ => Complex.I) f 0 :=
    HolomorphicChange.standard _ _ smooth
      (Eventually.of_forall fun y _ => by rw [d,d,one_smul])
  have jac (j k : ι) : c.jac 0 j k = star (v k) := by
    change fderiv ℝ f 0 1 k = _
    rw [d,one_smul]
    rfl
  have reg : ContDiffAt ℝ 2 u (f 0) := by rw [center]; exact hu
  have e := congrArg (fun A : Matrix ι ι ℂ => A i i) (c.hessian (contDiff_ofReal reg))
  change dz 1 Complex.I (dbar 1 Complex.I (complexify (u ∘ f))) 0 =
    (c.jac 0 * gram X Y (complexify u) (f 0) * (c.jac 0)ᴴ) i i at e
  rw [dz_dbar_diagonal (reg.comp 0 smooth),center,Matrix.mul_assoc] at e
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, jac, star_star,
    Pi.star_apply, Matrix.mulVec, dotProduct] using! e.symm

theorem gram_posSemidef_iff_line (hu : ContDiffAt ℝ 2 u x) :
    (gram X Y (complexify u) x).PosSemidef ↔
      ∀ v : ι → ℂ, 0 ≤ Δ (fun z : ℂ => u (x + z • v)) 0 := by
  constructor
  · intro psd v
    have h := psd.dotProduct_mulVec_nonneg (star v)
    rw [gram_quadratic_line hu,star_star] at h
    have p := (Complex.nonneg_iff.mp h).1
    rw [Complex.ofReal_re] at p
    linarith only [p]
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j : 1
      exact conj_metric X Y (contDiff_ofReal hu) (fun _ => Complex.conj_ofReal _) j i
    intro v
    rw [gram_quadratic_line hu]
    exact Complex.nonneg_iff.mpr ⟨div_nonneg (h (star v)) (by norm_num), rfl⟩

end ComplexCoordinates
end Kahler
