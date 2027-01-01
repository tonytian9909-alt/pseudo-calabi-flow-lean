module

public import Kahler.LichnerowiczScale
public import Kahler.CauchyRiemann
public import Kahler.Dbar.DbarProduct

/-! # The antiholomorphic derivative of a raised gradient

In complex normal coordinates the inverse matrix equals the identity
and has vanishing first derivatives at the center. Thus the components
of ∂̄grad are conjugates of the pure second derivatives there.
-/
@[expose] public section
noncomputable section
namespace Kahler.NormalPair
open ComplexHessian MatrixCalculus ComplexCoordinates Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {P : E → ℂ}

/-- Conjugating the raised ∂ derivatives gives the real gradient of
a real potential, written as a complex vector. -/
def raised (P : E → ℂ) (z : E) : ι → ℂ :=
  star (s.inverseBase z *ᵥ ScalarHessian.grad s.X s.Y P z)

private theorem smooth_term (hp : ContDiffAt ℝ 2 P s.x) (i j : ι) :
    DifferentiableAt ℝ (fun y => s.inverseBase y i j * s.component P j y) s.x :=
  ((contDiffAt_entries.mp s.smooth_inverseBase i j).differentiableAt (by norm_num)).fun_mul
    ((contDiff_dz _ _ hp (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem differentiableAt_raised (hp : ContDiffAt ℝ 2 P s.x) :
    DifferentiableAt ℝ (s.raised P) s.x := by
  refine differentiableAt_pi.mpr fun i => Complex.conjCLE.differentiableAt.comp _ ?_
  exact DifferentiableAt.fun_sum fun j _ => s.smooth_term hp i j

theorem dbar_raised (hp : ContDiffAt ℝ 2 P s.x) (i k : ι) :
    dbar (s.X k) (s.Y k) (fun y => s.raised P y i) s.x =
      conj (dz (s.X k) (s.Y k) (s.component P i) s.x) := by
  let a (j : ι) (y : E) := s.inverseBase y i j * s.component P j y
  have da (j : ι) : DifferentiableAt ℝ (a j) s.x := s.smooth_term hp i j
  have e (j : ι) : dz (s.X k) (s.Y k) (a j) s.x =
      (1 : Matrix ι ι ℂ) i j * dz (s.X k) (s.Y k) (s.component P j) s.x := by
    unfold a
    rw [dz_mul (f := s.component P j) _ _ ((contDiffAt_entries.mp s.smooth_inverseBase i j).differentiableAt (by norm_num))
      ((contDiff_dz _ _ hp (m := 1) (by norm_num)).differentiableAt one_ne_zero),
      ← zMat_entry s.X s.Y (s.smooth_inverseBase.differentiableAt (by norm_num)),
      s.z_inverseBase, s.inverseBase_eq]
    simp
  have sum : dz (s.X k) (s.Y k) (fun y => ∑ j, a j y) s.x =
      ∑ j, dz (s.X k) (s.Y k) (a j) s.x := by
    simp only [dz, fderiv_fun_sum (fun j _ => da j), _root_.sum_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  change dbar _ _ (fun y => conj (∑ j, a j y)) s.x = _
  rw [← conj_dz _ _ (DifferentiableAt.fun_sum fun j _ => da j), sum]
  simp [e, Matrix.one_apply]

theorem pureEnergy_eq_dbar_raised (hp : ContDiffAt ℝ 2 P s.x) :
    s.pureEnergy P =
      ∑ i, ∑ k, ‖dbar (s.X k) (s.Y k) (fun y => s.raised P y i) s.x‖^2 := by
  simp only [pureEnergy, s.dbar_raised hp, Complex.norm_conj]

theorem pureEnergy_zero_iff_differentiable {s : NormalPair ι (ι → ℂ)}
    {P : (ι → ℂ) → ℂ} (hx : s.X = ComplexCoordinates.X) (hy : s.Y = ComplexCoordinates.Y) (hp : ContDiffAt ℝ 2 P s.x) :
    s.pureEnergy P = 0 ↔ DifferentiableAt ℂ (s.raised P) s.x := by
  rw [s.pureEnergy_eq_zero_iff, differentiableAt_pi]
  have eq (i k : ι) := s.dbar_raised hp i k
  simp only [hx, hy] at eq ⊢
  constructor
  · intro zero i
    refine (hasFDerivAt_of_dbar_zero
      (differentiableAt_pi.mp (s.differentiableAt_raised hp) i) fun j => ?_).differentiableAt
    rw [eq, zero, map_zero]
  · intro h i k
    have z := dbar_holomorphic (h i) k
    rw [eq] at z
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp z

end Kahler.NormalPair
