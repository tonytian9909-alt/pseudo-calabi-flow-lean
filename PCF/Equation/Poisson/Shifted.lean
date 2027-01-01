module

public import LCMA.ShiftedCover
public import PCF.ShortTime.Elliptic

/-! # Reuse of the projected Poisson operator from the short-time problem

The gauge and the derivatives of the operator are irrelevant at a
single metric. Its projected range and kernel are exactly the two
facts needed for the compact perturbation argument. The weighted
operator can also be read from the unweighted one via multiplication
by the reciprocal density.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Poisson
open Kahler ComplexCover MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (P : Poisson E Y) {q : E}

/-- Supply the evaluation of the original Poisson operator in the
weighted coordinates of the LCMA equation. -/
def slicePoisson (hq : q ∈ P.U)
    (s : Shifted.Realization g.val (fun x => Real.exp (b.ratio g.val x)) (P.lap q) P.one) :
    LCMA.SlicePoisson g E Y :=
  ⟨P.lap q, P.one, P.onto q hq, P.kernel q hq, P.constants q hq, s⟩

/-- With the ordinary Laplacian realized in moving-mean-zero coordinates,
only bounded multiplication by exp(−F) is needed to change coordinates. -/
def slicePoissonOfLaplacian (hq : q ∈ P.U)
    (s : Shifted.Realization g.val (fun _ => 1) (P.lap q) P.one)
    (M : (Y × ℝ) →L[ℝ] Y × ℝ)
    (mul : ∀ x y, s.ev x (M y) = Real.exp (-b.ratio g.val x) * s.ev x y) :
    LCMA.SlicePoisson g E Y :=
  P.slicePoisson hq (s.reweight (fun _ => (Real.exp_pos _).ne') M
    (fun x y => by rw [mul, Real.exp_neg, div_eq_mul_inv, mul_comm]))

end PCF.ParabolicTheory.Poisson
