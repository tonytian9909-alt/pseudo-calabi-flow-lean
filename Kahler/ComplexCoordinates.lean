module

public import Kahler.HolomorphicChange
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Standard complex directions and the row Jacobian

The Jacobian has the differentiating variable in the row, so our
congruence is A G Aᴴ. The real axes and imaginary axes have no factor
of two. Both Wirtinger derivatives themselves already include 1/2.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

def X (i : ι) : ι → ℂ := Pi.single i 1
def Y (i : ι) : ι → ℂ := Pi.single i Complex.I

theorem Y_eq (i : ι) : Y i = Complex.I • X i := by
  funext j
  by_cases h : j = i <;> simp [Y, X, h]

variable [Fintype ι] {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}

def jac (f : (ι → ℂ) → ι → ℂ) (z : ι → ℂ) :=
  Matrix.of fun i k => fderiv ℝ f z (X i) k

theorem jac_apply (h : DifferentiableAt ℂ f z) (i k : ι) :
    jac f z i k = fderiv ℂ f z (X i) k := by
  rw [jac, Matrix.of_apply, h.fderiv_restrictScalars ℝ]
  rfl

theorem cr (h : DifferentiableAt ℂ f z) (i : ι) :
    fderiv ℝ f z (Y i) = Complex.I • fderiv ℝ f z (X i) := by
  rw [Y_eq, h.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ f z) _ _

def hol (h : ContDiffAt ℂ 2 f z) : HolomorphicChange X Y X Y f z :=
  HolomorphicChange.standard X Y (h.restrict_scalars ℝ)
    ((h.eventually (by simp)).mono fun _ d => cr (d.differentiableAt (by norm_num)))

theorem hol_jac (h : ContDiffAt ℂ 2 f z) : (hol h).jac = jac f := rfl

end Kahler.ComplexCoordinates
