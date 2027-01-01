module

public import Kahler.NormalBochner
import Mathlib.Tactic.Ring

/-! # Exponentially weighted Bochner calculation

The two terms in ∂|∂P|² involve the pure and mixed Hessians. We keep
their Cauchy–Schwarz bounds separate for the two square completions.
-/

@[expose] public section
noncomputable section
namespace Kahler.NormalPair
open ComplexHessian ScalarHessian Filter
open scoped Matrix.Norms.Operator ComplexConjugate Topology RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {P Z : E → ℂ}

def pureTerm (P : E → ℂ) (i k : ι) :=
  conj (s.component P i s.x) * dz (s.X k) (s.Y k) (s.component P i) s.x

def mixedTerm (P : E → ℂ) (i k : ι) :=
  s.component P i s.x * conj (dbar (s.X k) (s.Y k) (s.component P i) s.x)

theorem dz_normSq (hp : ContDiffAt ℝ 3 P s.x) (k : ι) :
    s.component (s.normSq P) k s.x =
      ∑ i, (s.mixedTerm P i k + s.pureTerm P i k) := by
  unfold normSq component
  rw [s.dz_traceBase ((s.smooth_gradientTensor hp).differentiableAt (by norm_num))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (s.smooth_component hp i).differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun y => conj (s.component P i y)) s.x :=
    Complex.conjCLE.differentiableAt.comp s.x h
  unfold mixedTerm pureTerm
  rw [conj_dbar _ _ h, dz_eq]
  exact dir_mul _ _ _ h hc

def cross (Z : E → ℂ) (t : ι → ι → ℂ) :=
  ∑ i, ∑ k, ⟪s.component Z k s.x, t i k⟫

theorem pairing_normSq (hp : ContDiffAt ℝ 3 P s.x) (Z : E → ℂ) :
    s.normalPairing Z (s.normSq P) = s.cross Z (s.pureTerm P) + s.cross Z (s.mixedTerm P) := by
  simp only [normalPairing, s.dz_normSq hp, inner_sum, inner_add_right, Finset.sum_add_distrib,
    cross]
  rw [add_comm, Finset.sum_comm, Finset.sum_comm (f := fun k i =>
    ⟪s.component Z k s.x, s.mixedTerm P i k⟫)]

/-- A cross term bounded by the gradient product and the chosen Hessian energy. -/
private theorem cross_sq_le (Z P : E → ℂ) (t d : ι → ι → ℂ)
    (ht : ∀ i k, ‖t i k‖ = ‖s.component P i s.x‖ * ‖d i k‖) :
    (s.cross Z t)^2 ≤ (s.normalPairing Z Z * (s.normSq P s.x).re) *
      (∑ i, ∑ k, ‖d i k‖^2) := by
  unfold cross normalPairing
  simp only [real_inner_self_eq_norm_sq, s.normSq_re]
  have h :
      (∑ k, ‖s.component Z k s.x‖^2) * (∑ i, ‖s.component P i s.x‖^2) =
        ∑ i, ∑ k, ‖s.component Z k s.x‖^2 * ‖s.component P i s.x‖^2 := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul]
  rw [h]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro i _
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ _ => sq_nonneg _) ?_
  intro k _
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (s.component Z k s.x) (t i k)) 2
  simpa only [sq_abs, ht, mul_pow, mul_assoc] using h

theorem pure_cross_le (Z P : E → ℂ) :
    (s.cross Z (s.pureTerm P))^2 ≤ (s.normalPairing Z Z * (s.normSq P s.x).re) *
      s.pureEnergy P :=
  s.cross_sq_le Z P _ (fun i k => dz (s.X k) (s.Y k) (s.component P i) s.x)
    (fun i k => by simp only [pureTerm, norm_mul, Complex.norm_conj])

theorem mixed_cross_le (Z P : E → ℂ) :
    (s.cross Z (s.mixedTerm P))^2 ≤ (s.normalPairing Z Z * (s.normSq P s.x).re) *
      s.mixedEnergy P :=
  s.cross_sq_le Z P _ (fun i k => dbar (s.X k) (s.Y k) (s.component P i) s.x)
    (fun i k => by simp only [mixedTerm, norm_mul, Complex.norm_conj])

private theorem metric_one (H V : E → ℂ) :
    Wedge.metric (fun _ => 1) (grad s.X s.Y H s.x) (grad s.X s.Y V s.x) =
      s.normalPairing H V := by
  simp only [Wedge.metric, one_mul]
  rfl

def exponent (K : ℝ) (Z : E → ℂ) (x : E) : ℂ := K * (Z x * Z x)

variable (K : ℝ)

private theorem component_exponent (hz : DifferentiableAt ℝ Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y) (k : ι) :
    s.component (exponent K Z) k s.x = (2*K*(Z s.x).re) • s.component Z k s.x := by
  have d := hz.fun_mul hz
  have h := dir_linear (s.X k) (s.Y k) (-Complex.I) (K:ℂ) 0 d d
  simp only [zero_mul, add_zero, dir_mul _ _ _ hz hz] at h
  unfold component exponent
  rw [dz_eq, h, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.conj_eq_iff_re.mp rz.self_of_nhds, Complex.ofReal_ofNat]
  ring

private theorem lap_exponent (hz : ContDiffAt ℝ 2 Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y) :
    s.normalLap (exponent K Z) =
      2*K*s.normalPairing Z Z + 2*K*(Z s.x).re*s.normalLap Z := by
  have h := lap_linear s.X s.Y (fun _ => 1) K 0 (hz.mul hz) (hz.mul hz)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, lap_mul _ _ _ hz hz rz rz,
    s.metric_one] at h
  unfold exponent normalLap
  rw [h]
  ring

private theorem pairing_exponent (hz : DifferentiableAt ℝ Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y) (V : E → ℂ) :
    s.normalPairing (exponent K Z) V = 2*K*(Z s.x).re * s.normalPairing Z V := by
  simp only [normalPairing, s.component_exponent K hz rz, real_inner_smul_left, Finset.mul_sum]

private theorem pairing_exponent_self (hz : DifferentiableAt ℝ Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y) :
    s.normalPairing (exponent K Z) (exponent K Z) =
      4*K^2*(Z s.x).re^2 * s.normalPairing Z Z := by
  simp only [normalPairing, s.component_exponent K hz rz, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

def weightedNorm (Z P : E → ℂ) (y : E) := Complex.exp (exponent K Z y) * s.normSq P y

theorem diff_weightedNorm (hp : ContDiffAt ℝ 3 P s.x) (hz : DifferentiableAt ℝ Z s.x) :
    DifferentiableAt ℝ (s.weightedNorm K Z P) s.x :=
  ((differentiableAt_const (K:ℂ)).mul (hz.mul hz)).cexp.mul
    ((s.smooth_normSq hp).differentiableAt (by norm_num))

section
variable {v d : E → ℂ}

theorem smooth_weightedNorm (δ : ℝ) (hv : ContDiffAt ℝ 2 v s.x) (hd : ContDiffAt ℝ 3 d s.x) :
    ContDiffAt ℝ 2 (s.weightedNorm δ v d) s.x :=
  (contDiffAt_const.mul (hv.mul hv)).cexp.mul (s.smooth_normSq hd)

theorem real_weightedNorm (δ : ℝ) (d : E → ℂ) (hr : ∀ᶠ y in 𝓝 s.x, conj (v y) = v y) :
    ∀ᶠ y in 𝓝 s.x, conj (s.weightedNorm δ v d y) = s.weightedNorm δ v d y := by
  filter_upwards [hr, s.real_normSq d] with y hy hc
  simp only [weightedNorm, exponent, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, hy, hc]

theorem weightedNorm_re (δ : ℝ) (d : E → ℂ) (hr : conj (v s.x) = v s.x) :
    (s.weightedNorm δ v d s.x).re = Real.exp (δ*(v s.x).re^2) * (s.normSq d s.x).re := by
  have he : exponent δ v s.x = ((δ*(v s.x).re^2 : ℝ) : ℂ) := by
    simp only [exponent, Complex.ofReal_mul, sq, Complex.conj_eq_iff_re.mp hr]
  rw [weightedNorm, he, ← Complex.ofReal_exp, Complex.re_ofReal_mul]

end

/-- The full exponential test before estimating either cross term or
the reference curvature. P may be complex. The exponent uses a real Z. -/
theorem weighted_bochner (hp : ContDiffAt ℝ 3 P s.x) (hz : ContDiffAt ℝ 2 Z s.x)
    (rz : ∀ᶠ y in 𝓝 s.x, conj (Z y) = Z y) :
    s.normalLap (s.weightedNorm K Z P) / Real.exp (K*(Z s.x).re^2) =
      (2*K*s.normalPairing Z Z + 2*K*(Z s.x).re*s.normalLap Z +
        4*K^2*(Z s.x).re^2*s.normalPairing Z Z) * (s.normSq P s.x).re +
        s.pureEnergy P + s.mixedEnergy P +
        2*(2*K*(Z s.x).re * s.cross Z (s.pureTerm P)) +
        2*(2*K*(Z s.x).re * s.cross Z (s.mixedTerm P)) +
        2*s.normalPairing P (s.complexLap P) + s.contract P (s.ricci s.g) -
        s.contract P (gram s.X s.Y s.reverseLogDensity s.x) := by
  have he : ContDiffAt ℝ 2 (exponent K Z) s.x := contDiffAt_const.mul (hz.mul hz)
  have re : ∀ᶠ y in 𝓝 s.x, conj (exponent K Z y) = exponent K Z y := by
    filter_upwards [rz] with y hy
    simp only [exponent, map_mul, Complex.conj_ofReal, hy]
  have hv : (exponent K Z s.x).re = K*(Z s.x).re^2 := by
    rw [exponent, Complex.re_ofReal_mul, Complex.mul_re,
      Complex.conj_eq_iff_im.mp rz.self_of_nhds, mul_zero, sub_zero, sq]
  have h := lap_exp_mul s.X s.Y (fun _ => 1) he (s.smooth_normSq hp) re (s.real_normSq P)
  have dz₀ := hz.differentiableAt (by norm_num)
  rw [hv, s.metric_one, s.metric_one, s.pairing_exponent_self K dz₀ rz,
    s.pairing_exponent K dz₀ rz, s.pairing_normSq hp] at h
  simp only [show ∀ V, ScalarHessian.lap s.X s.Y (fun _ => 1) V s.x = s.normalLap V
    from fun V => rfl] at h
  rw [s.lap_exponent K hz rz, s.bochner hp, s.contract_change] at h
  unfold weightedNorm
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  ring

end Kahler.NormalPair
