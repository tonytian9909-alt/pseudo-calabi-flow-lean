module

public import Kahler.RicciVolume
public import Kahler.KahlerChristoffel
public import Kahler.RealGram
public import Kahler.RicciPolarization
import Mathlib.Tactic.Positivity

/-! # The Ricci tensor of a Kähler potential in complex coordinates

Work on an open set in complex affine space. The real metric is twice
the real part of the complex metric. The factor 2ⁿ in its volume has
zero logarithmic derivative. There is no flow or compactness assumption.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open ComplexCoordinates ComplexHessian Filter
open PotentialChart (complexify)
open scoped ComplexOrder Topology Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => (ι → ℂ)

omit [DecidableEq ι] in
theorem realMetricForm_I (A : Matrix ι ι ℂ) (u v : E) :
    realMetricForm A (Complex.I • u) (Complex.I • v) = realMetricForm A u v := by
  rw [realMetricForm_I_right, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  simp

variable {f : (ι → ℂ) → ℝ} {x : ι → ℂ}
local notation "G" => (gram (X (ι := ι)) Y (complexify f))
local notation "Bᵣ" => (fun y : (ι → ℂ) => realMetricForm (gram X Y (complexify f) y))

theorem gram_isMetricAt (hp : (G x).PosDef) : IsMetricAt Bᵣ x :=
  ⟨realMetricForm_symm hp.isHermitian, realMetricForm_pos hp⟩

theorem contDiffAt_gramForm (hf : ContDiffAt ℝ 4 f x) : ContDiffAt ℝ 2 Bᵣ x :=
  realMetricForm_contDiffAt (contDiffAt_entries.mp
    (contDiff_gram (m := 2) X Y (contDiff_ofReal hf) (by norm_num)))

omit [DecidableEq ι] in
theorem realMetricForm_neg (A : Matrix ι ι ℂ) (u v : E) :
    realMetricForm (-A) u v = -realMetricForm A u v := by
  rw [← realMetricFormCLM_apply, map_neg]
  rfl

theorem contDiffAt_logGramDet (hf : ContDiffAt ℝ 4 f x) (hp : (G x).PosDef) :
    ContDiffAt ℝ 2 (fun y => Real.log (G y).det.re) x := by
  have dg : ContDiffAt ℝ 2 G x := contDiff_gram X Y (contDiff_ofReal hf) (by norm_num)
  have pos := (Complex.pos_iff.mp hp.det_pos).1
  exact (Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_det dg)).log pos.ne'

theorem ricciContraction_hessian_self (hf : ContDiffAt ℝ 4 f x)
    (hp : ∀ᶠ y in 𝓝 x, (G y).PosDef) (v : E) :
    ricciContraction (christoffel Bᵣ) x v v =
      realMetricForm (-gram X Y (complexify (fun y => Real.log (G y).det.re)) x) v v := by
  let J : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  have jj (u : E) : J (J u) = -u := by simp [J, smul_smul]
  have h : ∀ᶠ y in 𝓝 x, IsMetricAt Bᵣ y := hp.mono fun _ hy => gram_isMetricAt hy
  have lin : ∀ᶠ y in 𝓝 x, ∀ u w, christoffel Bᵣ y u (J w) = J (christoffel Bᵣ y u w) := by
    filter_upwards [hp, hf.eventually (by simp)] with y hy dy
    exact christoffel_complex (dy.of_le (by norm_num)) hy
  have d := contDiffAt_gramForm hf
  have dl := contDiffAt_logGramDet hf hp.self_of_nhds
  have vol : ∀ᶠ y in 𝓝 x, Real.log (gramDensity realCoordinateBasis Bᵣ y) =
      Real.log (2 ^ Fintype.card ι) + Real.log (G y).det.re := by
    filter_upwards [hp] with y hy
    have eq : gramDensity realCoordinateBasis Bᵣ y = 2 ^ Fintype.card ι * (G y).det.re :=
      sqrt_det_realGram hy
    rw [eq, Real.log_mul (by positivity) (Complex.pos_iff.mp hy.det_pos).1.ne']
  rw [realMetricForm_neg, realMetricForm_gram dl]
  have iso : ∀ u w, Bᵣ x (J u) (J w) = Bᵣ x u w := realMetricForm_I (G x)
  have key := ricciContraction_logDensity (B := Bᵣ) (x := x)
    (f := fun y => Real.log (G y).det.re) (c := Real.log (2 ^ Fintype.card ι))
    (realCoordinateBasis (ι := ι)) J jj h d iso lin dl vol v
  have jv : J v = Complex.I • v := rfl
  rwa [jv] at key

theorem ricciContraction_hessian (hf : ContDiffAt ℝ 4 f x)
    (hp : ∀ᶠ y in 𝓝 x, (G y).PosDef) (v w : E) :
    ricciContraction (christoffel Bᵣ) x v w =
      realMetricForm (-gram X Y (complexify (fun y => Real.log (G y).det.re)) x) v w := by
  have h : ∀ᶠ y in 𝓝 x, IsMetricAt Bᵣ y := hp.mono fun _ hy => gram_isMetricAt hy
  have dl := contDiffAt_logGramDet hf hp.self_of_nhds
  have herm : (gram X Y (complexify (fun y => Real.log (G y).det.re)) x).IsHermitian := by
    ext i j : 1
    exact conj_metric X Y (contDiff_ofReal dl) (fun _ => Complex.conj_ofReal _) j i
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [ricciContraction_polarization h (contDiffAt_gramForm hf), realMetricForm_polarization herm.neg,
    ricciContraction_hessian_self hf hp, ricciContraction_hessian_self hf hp,
    ricciContraction_hessian_self hf hp]

end Kahler.MatrixCalculus
