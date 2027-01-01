module

public import Kahler.RealFlux
public import Kahler.MixedGradient
public import Kahler.NormalPair
import Mathlib.Tactic.Ring

/-! # Divergence of the cofactor with a gradient in the mixed slot

Use the positive slot ∂P ⊗ ∂̄P, with ∂ᵢ = (Xᵢ − iYᵢ)/2. The mixed trace
against H is Q tr(W H) − tr(W (∂P ⊗ ∂̄P) W H), where W = g⁻¹. The
cofactor includes det g. For ordinary exterior powers in dimension n ≥ 2
the corresponding form convention is n(n−1) times the mixed wedge ratio.
With dᶜ = i(∂̄ − ∂)/2 the ordering dᶜP ∧ dP reverses this sign.
The results below concern matrix contractions in fixed coordinates.

The identity for the Hessian of P²/2 suggests a correction by P Hess P.
For the derivative at x one can use (P − P(x)) Hess P(x) instead.
This only requires two derivatives of P and avoids all third derivatives
of P, even in intermediate formulas.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Matrix MatrixCalculus ComplexHessian
open scoped Matrix.Norms.Operator ComplexConjugate Topology

variable {E ι : Type*}

namespace MatrixCalculus

variable [Fintype ι] [DecidableEq ι] (g h k : E → Matrix ι ι ℂ)

/-- Linear dependence on the mixed slot, also for a variable coefficient. -/
theorem mixedCofactor_add_smul (r : E → ℂ) :
    mixedCofactor g (fun y => h y + r y • k y) =
      fun y => mixedCofactor g h y + r y • mixedCofactor g k y := by
  funext y
  simp only [mixedCofactor, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    trace_add, trace_smul, add_smul, smul_assoc, add_sub_add_comm, smul_add, smul_sub]
  rw [smul_comm (g y).det (r y), smul_comm (g y).det (r y)]

/-- Mixed contraction with the determinant included. -/
theorem mixedCofactor_trace (x : E) (H : Matrix ι ι ℂ) :
    let W := (g x)⁻¹
    (mixedCofactor g h x * H).trace =
      (g x).det * ((W * h x).trace * (W * H).trace - (W * h x * W * H).trace) := by
  simp only [mixedCofactor, Matrix.smul_mul, Matrix.sub_mul, trace_sub, trace_smul, smul_eq_mul]

/-- In dimension one every mixed term vanishes, without division by n−1. -/
theorem mixedCofactor_subsingleton [Subsingleton ι] (x : E) : mixedCofactor g h x = 0 := by
  ext i j : 1
  have : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  simp [mixedCofactor, Matrix.trace, Matrix.mul_apply, Subsingleton.elim j i,
    show (default : ι) = i from Subsingleton.elim _ _]

/-- The column of a rank-one slot is in the kernel of the mixed cofactor. -/
theorem mixedCofactor_rank_one_mulVec {h : E → Matrix ι ι ℂ} {x : E} {v w : ι → ℂ}
    (hh : h x = vecMulVec v w) : mixedCofactor g h x *ᵥ v = 0 := by
  rw [mixedCofactor, hh, smul_mulVec, sub_mulVec, smul_mulVec, mul_vecMulVec, trace_vecMulVec,
    ← mulVec_mulVec, vecMulVec_mulVec, dotProduct_comm]
  ext i
  simp

end MatrixCalculus

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : ι → E) {x : E} {p u f : E → ℂ}

namespace ComplexHessian

theorem dz_mul (X Y : E) (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x) :
    dz X Y (fun y => u y * f y) x = u x * dz X Y f x + f x * dz X Y u x := by
  rw [dz_eq]
  exact ScalarHessian.dir_mul _ _ _ hu hf

private theorem dz_corrected (X Y : E) (hu : DifferentiableAt ℝ u x)
    (hp : DifferentiableAt ℝ p x) (hf : DifferentiableAt ℝ f x) :
    dz X Y (fun y => u y + (p y - p x) * f y) x =
      dz X Y u x + dz X Y p x * f x := by
  rw [dz_eq, ScalarHessian.dir_add _ _ _ hu ((hp.sub_const _).fun_mul hf),
    ScalarHessian.dir_mul _ _ _ (hp.sub_const _) hf]
  simp only [sub_self, zero_mul, zero_add, dir, fderiv_sub_const, mul_comm (f x)]

/-- For real P the second vector is the conjugate of the first. -/
def gradientProduct (p : E → ℂ) (y : E) : Matrix ι ι ℂ :=
  vecMulVec (ScalarHessian.grad X Y p y) (fun j => dbar (X j) (Y j) p y)

theorem gram_halfSquare (hp : ContDiffAt ℝ 2 p x) :
    gram X Y (fun y => p y ^ 2 / 2) x =
      gradientProduct X Y p x + p x • gram X Y p x := by
  have e : (fun y => p y ^ 2 / 2) = (fun y => (1 / 2 : ℂ) * (p y * p y) + 0 * p y) := by
    funext y
    ring
  rw [e]
  ext i j : 1
  simp only [gram, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    gradientProduct, vecMulVec_apply, ScalarHessian.grad,
    ScalarHessian.metric_linear X Y _ _ (hp.mul hp) hp, ScalarHessian.metric_mul X Y hp hp]
  ring

theorem gradientProduct_eq_tensor (hp : DifferentiableAt ℝ p x)
    (hr : ∀ᶠ y in 𝓝 x, conj (p y) = p y) :
    gradientProduct X Y p x = MixedGradient.tensor (ScalarHessian.grad X Y p x) := by
  ext i j : 1
  simp only [gradientProduct, vecMulVec_apply, ScalarHessian.dbar_real _ _ hp hr,
    MixedGradient.tensor, Matrix.of_apply, ScalarHessian.grad]

variable [Fintype ι]

theorem contDiff_gradientProduct (hp : ContDiffAt ℝ 2 p x) :
    ContDiffAt ℝ 1 (gradientProduct X Y p) x :=
  contDiffAt_entries.mpr fun i j =>
    (contDiff_dz (X i) (Y i) hp (m := 1) (by norm_num)).mul
      (contDiff_dbar (X j) (Y j) hp (by norm_num))

private theorem zMat_gradientProduct (hp : ContDiffAt ℝ 2 p x) (i k l : ι) :
    zMat X Y i (gradientProduct X Y p) x k l =
      dz (X k) (Y k) p x * gram X Y p x i l +
        dbar (X l) (Y l) p x * dz (X i) (Y i) (dz (X k) (Y k) p) x := by
  rw [zMat_entry X Y ((contDiff_gradientProduct X Y hp).differentiableAt one_ne_zero)]
  exact dz_mul _ _
    ((contDiff_dz (X k) (Y k) hp (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((contDiff_dbar (X l) (Y l) hp (m := 1) (by norm_num)).differentiableAt one_ne_zero)

variable [DecidableEq ι] {g h : E → Matrix ι ι ℂ}

def gradientCofactor (g : E → Matrix ι ι ℂ) (p : E → ℂ) :=
  mixedCofactor g (gradientProduct X Y p)

/-- Decomposition by Hessians, with no loss of a factor of two. -/
theorem gradientCofactor_halfSquare (g : E → Matrix ι ι ℂ) (hp : ContDiffAt ℝ 2 p x) :
    gradientCofactor X Y g p x =
      mixedCofactor g (gram X Y (fun y => p y ^ 2 / 2)) x -
        p x • mixedCofactor g (gram X Y p) x := by
  rw [eq_sub_iff_add_eq, gradientCofactor,
    ← congrFun (mixedCofactor_add_smul g (gradientProduct X Y p) (gram X Y p) p) x]
  simp only [mixedCofactor, gram_halfSquare X Y hp]

theorem contDiff_gradientCofactor (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det)
    (hp : ContDiffAt ℝ 2 p x) :
    ContDiffAt ℝ 1 (gradientCofactor X Y g p) x :=
  contDiffAt_mixedCofactor hg (contDiff_gradientProduct X Y hp) hu

theorem gradientCofactor_mulVec (g : E → Matrix ι ι ℂ) (p : E → ℂ) (x : E) :
    gradientCofactor X Y g p x *ᵥ ScalarHessian.grad X Y p x = 0 :=
  mixedCofactor_rank_one_mulVec g (w := fun j => dbar (X j) (Y j) p x) rfl

/-- Correct an unsymmetric first derivative of h by the differential
of a scalar times a fixed matrix. Only the correction contributes to
the row divergence, with the opposite sign. -/
theorem dz_mixedCofactor_corrected (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det)
    (hs : ∀ i k l, zMat X Y i g x k l = zMat X Y k g x i l)
    (hh : DifferentiableAt ℝ h x) (hp : DifferentiableAt ℝ p x) (B : Matrix ι ι ℂ)
    (hc : ∀ i k l, zMat X Y i h x k l + dz (X i) (Y i) p x * B k l =
      zMat X Y k h x i l + dz (X k) (Y k) p x * B i l) (j : ι) :
    (∑ i, dz (X i) (Y i) (fun y => mixedCofactor g h y j i) x) =
      -∑ i, dz (X i) (Y i) p x * mixedCofactor g (fun _ => B) x j i := by
  let H (y : E) := h y + (p y - p x) • B
  have dH : DifferentiableAt ℝ H x :=
    hh.fun_add ((hp.sub_const _).fun_smul (differentiableAt_const B))
  have e (i k l : ι) : zMat X Y i H x k l =
      zMat X Y i h x k l + dz (X i) (Y i) p x * B k l := by
    rw [zMat_entry X Y dH, zMat_entry X Y hh]
    exact dz_corrected _ _ ((entry (𝕜 := ℂ) k l).differentiableAt.comp x hh)
      hp (differentiableAt_const _)
  have hH (i k l : ι) : zMat X Y i H x k l = zMat X Y k H x i l := by rw [e, e, hc]
  have hz : (∑ i, zMat X Y i (mixedCofactor g H) x j i) = 0 :=
    mixedCofactor_divergence X Y (-Complex.I) hg dH hu hs hH j
  have d₁ := mixedCofactor_differentiableAt hg hh hu
  have d₂ := mixedCofactor_differentiableAt hg (differentiableAt_const B) hu
  have e' (i : ι) : zMat X Y i (mixedCofactor g H) x j i =
      dz (X i) (Y i) (fun y => mixedCofactor g h y j i) x +
      dz (X i) (Y i) p x * mixedCofactor g (fun _ => B) x j i := by
    rw [zMat_entry X Y (mixedCofactor_differentiableAt hg dH hu)]
    unfold H
    rw [mixedCofactor_add_smul g h (fun _ => B)]
    exact dz_corrected _ _ ((entry (𝕜 := ℂ) j i).differentiableAt.comp x d₁) hp
      ((entry (𝕜 := ℂ) j i).differentiableAt.comp x d₂)
  simp only [e', Finset.sum_add_distrib] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Cancellation of the metric derivatives and the pure second derivatives.
The remaining contraction only involves the mixed Hessian and ∂P. -/
theorem dz_gradientCofactor (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det)
    (hs : ∀ i k l, zMat X Y i g x k l = zMat X Y k g x i l)
    (hp : ContDiffAt ℝ 2 p x) (j : ι) :
    (∑ i, dz (X i) (Y i) (fun y => gradientCofactor X Y g p y j i) x) =
      -∑ i, dz (X i) (Y i) p x * mixedCofactor g (gram X Y p) x j i := by
  refine dz_mixedCofactor_corrected X Y hg hu hs
    ((contDiff_gradientProduct X Y hp).differentiableAt one_ne_zero)
    (hp.differentiableAt (by norm_num)) (gram X Y p x) ?_ j
  intro i k l
  rw [zMat_gradientProduct X Y hp, zMat_gradientProduct X Y hp, dz_dz _ _ _ _ hp]
  ring

end ComplexHessian

namespace RealFlux

variable [Fintype ι] {C : E → Matrix ι ι ℂ}

/-- Product rule allowing nonzero row divergence. -/
theorem dz_coeff (hc : ContDiffAt ℝ 1 C x) (hf : ContDiffAt ℝ 2 f x) :
    (∑ j, ∑ i, dz (X i) (Y i) (coeff X Y C f j i) x) =
      (C x * gram X Y f x).trace +
        ∑ j, dbar (X j) (Y j) f x * ∑ i, dz (X i) (Y i) (fun y => C y j i) x := by
  unfold Matrix.trace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => dz_mul _ _
    ((contDiffAt_entries.mp hc j i).differentiableAt one_ne_zero)
    ((contDiff_dbar (X j) (Y j) hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem coeff_pair (C : E → Matrix ι ι ℂ) (u : E → ℂ) (hf : DifferentiableAt ℝ f x)
    (hr : ∀ᶠ y in 𝓝 x, conj (f y) = f y) :
    (∑ j, ∑ i, dz (X i) (Y i) u x * coeff X Y C f j i x).re =
      MixedGradient.pair (C x) (ScalarHessian.grad X Y u x) (ScalarHessian.grad X Y f x) := by
  simp only [MixedGradient.pair, ScalarHessian.grad, coeff, ScalarHessian.dbar_real _ _ hf hr]

variable [DecidableEq ι] {g : E → Matrix ι ι ℂ}

/-- The flux has zero pairing with P in any frame. This also cancels
the term produced by differentiating a scalar weight depending only on P. -/
theorem coeff_gradientCofactor_self (g : E → Matrix ι ι ℂ) (p f : E → ℂ) (x : E) :
    (∑ j, ∑ i, dz (X i) (Y i) p x * coeff X Y (gradientCofactor X Y g p) f j i x) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := congrFun (gradientCofactor_mulVec X Y g p x) j
  simp only [mulVec, dotProduct, ScalarHessian.grad, Pi.zero_apply] at h
  simp only [coeff, ← mul_assoc, ← Finset.sum_mul]
  simp only [mul_comm (dz _ _ p x), h, zero_mul]

/-- The correction to the Hessian term has a minus sign and the same
mixed density as in the row divergence. No reality hypothesis is needed. -/
theorem dz_coeff_gradientCofactor (hg : ContDiffAt ℝ 1 g x) (hu : IsUnit (g x).det)
    (hs : ∀ i k l, zMat X Y i g x k l = zMat X Y k g x i l)
    (hp : ContDiffAt ℝ 2 p x) (hf : ContDiffAt ℝ 2 f x) :
    (∑ j, ∑ i, dz (X i) (Y i) (coeff X Y (gradientCofactor X Y g p) f j i) x) =
      (gradientCofactor X Y g p x * gram X Y f x).trace -
        ∑ j, ∑ i, dz (X i) (Y i) p x * coeff X Y (mixedCofactor g (gram X Y p)) f j i x := by
  rw [dz_coeff X Y (contDiff_gradientCofactor X Y hg hu hp) hf]
  simp only [dz_gradientCofactor X Y hg hu hs hp, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, coeff, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Real divergence for a metric given by a C³ local potential.
The pressure need only be real in a neighborhood of x. -/
theorem divergence_gradientCofactor_at (hu : ContDiffAt ℝ 3 u x)
    (hg : IsUnit (gram X Y u x).det) (hp : ContDiffAt ℝ 2 p x)
    (hr : ∀ᶠ y in 𝓝 x, conj (p y) = p y) (hf : ContDiffAt ℝ 2 f x) :
    let G := gram X Y u
    let A := gradientCofactor X Y G p
    (∑ k, fderiv ℝ (components (coeff X Y A f) k) x (dirs X Y k)) =
      (A x * gram X Y f x).trace.re -
        pair X Y (mixedCofactor G (gram X Y p)) f (fun y => (p y).re) x := by
  have hc := contDiff_gram X Y hu (m := 1) (by norm_num)
  have hA := contDiff_gradientCofactor X Y hc hg hp
  have he : (fun y => ((p y).re : ℂ)) =ᶠ[𝓝 x] p := hr.mono fun _ => Complex.conj_eq_iff_re.mp
  dsimp only
  rw [divergence X Y (fun j i => (coeff_smooth_at X Y hA hf j i).differentiableAt one_ne_zero),
    dz_coeff_gradientCofactor X Y hc hg (zMat_gram_symm X Y hu) hp hf, Complex.sub_re]
  simp only [pair, dz_congr _ _ he]

/-- Product rule for any differentiable real weight, including signed tests. -/
theorem divergence_weighted_gradientCofactor_at {a : E → ℝ} (hu : ContDiffAt ℝ 3 u x)
    (hg : IsUnit (gram X Y u x).det) (hp : ContDiffAt ℝ 2 p x)
    (hr : ∀ᶠ y in 𝓝 x, conj (p y) = p y) (hf : ContDiffAt ℝ 2 f x)
    (ha : DifferentiableAt ℝ a x) :
    let G := gram X Y u
    let A := gradientCofactor X Y G p
    (∑ k, fderiv ℝ (a * components (coeff X Y A f) k) x (dirs X Y k)) =
      a x * ((A x * gram X Y f x).trace.re -
        pair X Y (mixedCofactor G (gram X Y p)) f (fun y => (p y).re) x) +
        pair X Y A f a x := by
  intro G A
  have hA := contDiff_gradientCofactor X Y (contDiff_gram X Y hu (by norm_num)) hg hp
  let V := components (coeff X Y A f)
  have h (k : Index ι) :
      fderiv ℝ (a * V k) x (dirs X Y k) = a x * fderiv ℝ (V k) x (dirs X Y k) +
        fderiv ℝ a x (dirs X Y k) * V k x := by
    rw [fderiv_mul ha ((components_smooth_at (coeff_smooth_at X Y hA hf) k).differentiableAt
      one_ne_zero), mul_comm _ (V k x)]
    rfl
  change (∑ k, fderiv ℝ (a * V k) x (dirs X Y k)) = _
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [divergence_gradientCofactor_at X Y hu hg hp hr hf, along X Y ha]
  rfl

end RealFlux

namespace NormalPair

open RealFlux ScalarHessian
variable [Fintype ι] [DecidableEq ι] (s : NormalPair ι E)

/-- All reductions to the identity metric are at the base point only. -/
theorem base_mixedCofactor (H : E → Matrix ι ι ℂ) :
    mixedCofactor s.g₀ H s.x = MixedGradient.mixed (H s.x) := by
  simp [mixedCofactor, g₀, s.base, MixedGradient.mixed]

theorem base_gradientCofactor (hp : DifferentiableAt ℝ p s.x)
    (rp : ∀ᶠ y in 𝓝 s.x, conj (p y) = p y) :
    gradientCofactor s.X s.Y s.g₀ p s.x =
      MixedGradient.mixed (MixedGradient.tensor (grad s.X s.Y p s.x)) := by
  rw [gradientCofactor, s.base_mixedCofactor, gradientProduct_eq_tensor _ _ hp rp]

theorem base_gradientCofactor_trace (hp : DifferentiableAt ℝ p s.x)
    (rp : ∀ᶠ y in 𝓝 s.x, conj (p y) = p y) (f : E → ℂ) :
    (gradientCofactor s.X s.Y s.g₀ p s.x * gram s.X s.Y f s.x).trace.re =
      (MixedGradient.mixed (MixedGradient.tensor (grad s.X s.Y p s.x)) *
        gram s.X s.Y f s.x).trace.re := by
  rw [s.base_gradientCofactor hp rp]

/-- The correction uses the full mixed Hessian of P. -/
theorem base_coeff_mixedCofactor (H : E → Matrix ι ι ℂ) (u : E → ℂ)
    (hf : DifferentiableAt ℝ f s.x) (rf : ∀ᶠ y in 𝓝 s.x, conj (f y) = f y) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i) u s.x *
      coeff s.X s.Y (mixedCofactor s.g₀ H) f j i s.x).re =
        MixedGradient.pair (MixedGradient.mixed (H s.x))
          (grad s.X s.Y u s.x) (grad s.X s.Y f s.x) := by
  rw [coeff_pair _ _ _ _ hf rf, s.base_mixedCofactor]

/-- The differentiated scalar test is paired through the rank-one insertion. -/
theorem base_coeff_gradientCofactor (hp : DifferentiableAt ℝ p s.x)
    (rp : ∀ᶠ y in 𝓝 s.x, conj (p y) = p y) (u : E → ℂ)
    (hf : DifferentiableAt ℝ f s.x) (rf : ∀ᶠ y in 𝓝 s.x, conj (f y) = f y) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i) u s.x *
      coeff s.X s.Y (gradientCofactor s.X s.Y s.g₀ p) f j i s.x).re =
        MixedGradient.pair (MixedGradient.mixed (MixedGradient.tensor (grad s.X s.Y p s.x)))
          (grad s.X s.Y u s.x) (grad s.X s.Y f s.x) := by
  rw [coeff_pair _ _ _ _ hf rf, s.base_gradientCofactor hp rp]

/-- Differentiate in the original chart before reducing the two
contractions at the normal point. The Hessian of P enters negatively. -/
theorem base_divergence_gradientCofactor (hp : ContDiffAt ℝ 2 p s.x)
    (rp : ∀ᶠ y in 𝓝 s.x, conj (p y) = p y)
    (hf : ContDiffAt ℝ 2 f s.x) (rf : ∀ᶠ y in 𝓝 s.x, conj (f y) = f y) :
    let A := gradientCofactor s.X s.Y s.g₀ p
    let v := grad s.X s.Y p s.x
    (∑ k, fderiv ℝ (components (coeff s.X s.Y A f) k) s.x (dirs s.X s.Y k)) =
      (MixedGradient.mixed (MixedGradient.tensor v) * gram s.X s.Y f s.x).trace.re -
        MixedGradient.pair (MixedGradient.mixed (gram s.X s.Y p s.x)) v
          (grad s.X s.Y f s.x) := by
  have hu : IsUnit (s.g₀ s.x).det := by simp [g₀, s.base]
  have hs := zMat_gram_symm s.X s.Y (s.baseSmooth.of_le (by norm_num))
  have hc := s.smooth_g₀.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hA := contDiff_gradientCofactor s.X s.Y hc hu hp
  dsimp only
  rw [divergence _ _ (fun j i => (coeff_smooth_at _ _ hA hf j i).differentiableAt one_ne_zero),
    dz_coeff_gradientCofactor _ _ hc hu hs hp hf, Complex.sub_re,
    s.base_gradientCofactor_trace (hp.differentiableAt (by norm_num)) rp,
    s.base_coeff_mixedCofactor _ _ (hf.differentiableAt (by norm_num)) rf]

end NormalPair
end Kahler
