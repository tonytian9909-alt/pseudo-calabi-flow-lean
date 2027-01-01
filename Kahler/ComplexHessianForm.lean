module

public import Kahler.RealMetricTransition
public import Kahler.UpperClassical
import Mathlib.Tactic.Ring

/-! # Real form of a complex Hessian

Use the Hessian transformation law with the identity map and a repeated
direction. Polarization then identifies the bilinear form, including its
normalization, without any positivity requirement.
-/

@[expose] public section
namespace Kahler.MatrixCalculus
open ComplexCoordinates ComplexHessian Matrix Filter
open PotentialChart (complexify)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℂ} {f : (ι → ℂ) → ℝ}

private theorem gram_direction (hf : ContDiffAt ℝ 2 f x) (v : ι → ℂ) :
    realMetricForm (gram X Y (complexify f) x) v v =
      (fderiv ℝ (fderiv ℝ f) x v v +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)) / 2 := by
  rcases isEmpty_or_nonempty ι with e | ne
  · rw [Subsingleton.elim v 0]
    simp
  obtain ⟨i⟩ := ne
  let h := HolomorphicChange.standard (fun _ : ι => v) (fun _ => Complex.I • v)
    (ψ := id) (z := x) contDiffAt_id (Eventually.of_forall fun _ _ => by simp)
  have jac : h.jac x = Matrix.of (fun _ : ι => v) := by
    ext j k : 1
    simp [h, HolomorphicChange.jac, HolomorphicChange.standard]
  have e := h.hessian (f := complexify f) (contDiff_ofReal hf)
  rw [jac, Matrix.mul_assoc] at e
  have q : dz v (Complex.I • v) (dbar v (Complex.I • v) (complexify f)) x =
      v ⬝ᵥ gram X Y (complexify f) x *ᵥ star v := by
    simpa only [gram, metric, X, Y, id_eq, Function.comp_id, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, Matrix.mulVec, dotProduct]
      using congrFun (congrFun e i) i
  rw [realMetricForm_apply, ← q, dz_dbar_diagonal hf, Complex.ofReal_re]
  ring

/-- With the convention `ω = i∂∂̄f`, the real metric is the J-invariant
part of the real Hessian. -/
theorem realMetricForm_gram (hf : ContDiffAt ℝ 2 f x) (u v : ι → ℂ) :
    realMetricForm (gram X Y (complexify f) x) u v =
      (fderiv ℝ (fderiv ℝ f) x u v +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • v)) / 2 := by
  have herm : (gram X Y (complexify f) x).IsHermitian := by
    ext i j : 1
    exact conj_metric X Y (contDiff_ofReal hf) (fun _ => Complex.conj_ofReal _) j i
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [realMetricForm_polarization herm, gram_direction hf, gram_direction hf, gram_direction hf]
  simp [smul_add, map_add]
  rw [hf.isSymmSndFDerivAt (by simp) v u,
    hf.isSymmSndFDerivAt (by simp) (Complex.I • v) (Complex.I • u)]
  ring

end Kahler.MatrixCalculus
