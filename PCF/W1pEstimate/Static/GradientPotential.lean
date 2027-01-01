module

public import Kahler.QuadraticWeight
public import Kahler.ScalarShift
public import Kahler.CofactorFrame
public import PCF.W1pEstimate.Static.GradientWeight

/-! # The spatial part of the potential gradient test

The background is normal and the moving metric is diagonal at x.
All terms, including the two Hessian cross terms, are computed in
these same fixed directions before any time derivatives are taken.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential.GradientWeight
open Kahler ScalarHessian Filter
open scoped ComplexConjugate Topology RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : GradientWeight) (s : NormalPair ι E)

/-- Complex-valued representation of the real exponent on the chart. -/
def exponent (y : E) : ℂ :=
  ((-b.lam : ℝ) : ℂ)*s.phi y + s.phi y*s.phi y + (b.δ:ℂ)*(s.F y*s.F y)

def test (K : ℝ) (y : E) := Complex.exp (b.exponent s y) * (s.normSq s.phi y + (K:ℂ))

theorem smooth_exponent : ContDiffAt ℝ 2 (b.exponent s) s.x :=
  QuadraticWeight.smooth_exponent s b.lam b.δ

theorem real_exponent : ∀ᶠ y in 𝓝 s.x, conj (b.exponent s y) = b.exponent s y :=
  QuadraticWeight.real_exponent s b.lam b.δ

theorem exponent_re :
    (b.exponent s s.x).re = b.H (s.phi s.x).re (s.F s.x).re :=
  QuadraticWeight.exponent_re s b.lam b.δ

theorem dz_exponent (i : ι) :
    s.component (b.exponent s) i s.x =
      (2*(s.phi s.x).re-b.lam) • s.component s.phi i s.x +
      (2*b.δ*(s.F s.x).re) • s.component s.F i s.x :=
  QuadraticWeight.dz_exponent s b.lam b.δ i

/-- Derivative of the weight including the moving volume. -/
theorem dz_drift (i : ι) : ScalarHessian.grad s.X s.Y (b.exponent s + s.F) s.x i =
    (2*(s.phi s.x).re-b.lam) • s.component s.phi i s.x +
      (1+2*b.δ*(s.F s.x).re) • s.component s.F i s.x := by
  have g := ScalarHessian.grad_linear s.X s.Y 1 1
    ((b.smooth_exponent s).differentiableAt (by norm_num))
    (s.smooth_F.differentiableAt (by norm_num)) i
  simp only [one_mul] at g
  change s.component (b.exponent s + s.F) i s.x =
    s.component (b.exponent s) i s.x + s.component s.F i s.x at g
  change s.component (b.exponent s + s.F) i s.x = _
  rw [g, b.dz_exponent, add_smul, one_smul, add_assoc, add_comm _ (s.component s.F i s.x)]

theorem pairing_exponent :
    s.normalPairing (b.exponent s) s.phi =
      (2*(s.phi s.x).re-b.lam)*(s.normSq s.phi s.x).re +
      2*b.δ*(s.F s.x).re*s.normalPairing s.F s.phi := by
  simp only [NormalPair.normalPairing, b.dz_exponent, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Finset.sum_add_distrib, ← Finset.mul_sum, s.normSq_re]

theorem lap_exponent :
    s.lap (b.exponent s) =
      (2*(s.phi s.x).re-b.lam)*(Fintype.card ι - Wedge.trace s.w) +
      2*b.δ*(s.F s.x).re*s.lap s.F +
      2*s.movingPairing s.phi s.phi + 2*b.δ*s.movingPairing s.F s.F :=
  QuadraticWeight.lap_exponent s b.lam b.δ

theorem gain_of_potentials {n : ℕ} (r : NormalPair (Fin n) E) (hn : 0 < n)
    (hf : |(r.F r.x).re| ≤ b.B) :
    b.gain n * (r.normSq r.phi r.x).re^((n:ℝ)⁻¹) ≤
      b.lam/2*Wedge.trace r.w + r.movingPairing r.phi r.phi/2 := by
  have det := r.density_prod.symm.trans r.density_exp
  have h := gradient_gain hn r.pos (fun i => sq_nonneg ‖r.component r.phi i r.x‖)
    det (T := Wedge.trace r.w) rfl (le_trans (le_abs_self _) hf) b.lam_ge
  rw [r.normSq_re]
  simp only [NormalPair.movingPairing, Wedge.metric, real_inner_self_eq_norm_sq,
    NormalPair.w, ← div_eq_inv_mul]
  exact h

variable (K : ℝ)

private theorem lap_shift :
    s.lap (fun y => s.normSq s.phi y + (K:ℂ)) = s.lap (s.normSq s.phi) :=
  lap_add_const _ _ _ _ _ _

private theorem grad_shift :
    grad s.X s.Y (fun y => s.normSq s.phi y + (K:ℂ)) s.x =
      grad s.X s.Y (s.normSq s.phi) s.x :=
  grad_add_const _ _ _ _ _

/-- The actual spatial product formula. Division by exp(H) gives the
normalization used in the evolution estimate. -/
theorem lap_test :
    s.lap (b.test s K) / Real.exp (b.H (s.phi s.x).re (s.F s.x).re) =
      (s.lap (b.exponent s) + s.movingPairing (b.exponent s) (b.exponent s)) *
        ((s.normSq s.phi s.x).re + K) + s.lap (s.normSq s.phi) +
      2*(s.pureCross (b.exponent s) + ((2*(s.phi s.x).re-b.lam)*(s.normSq s.phi s.x).re +
        2*b.δ*(s.F s.x).re * s.normalPairing s.F s.phi - s.movingPairing (b.exponent s) s.phi)) := by
  have hg := s.smooth_normSq (s.smooth_phi.of_le (by norm_num))
  have rg : ∀ᶠ y in 𝓝 s.x, conj (s.normSq s.phi y + (K:ℂ)) = s.normSq s.phi y + (K:ℂ) := by
    filter_upwards [s.real_normSq s.phi] with y hy
    rw [map_add, hy, Complex.conj_ofReal]
  have h := lap_exp_mul s.X s.Y s.w (b.smooth_exponent s) (hg.add contDiffAt_const)
    (b.real_exponent s) rg
  rw [b.exponent_re, Complex.add_re, Complex.ofReal_re, grad_shift] at h
  have hs := lap_shift s K
  have hm := s.movingPairing_normSq_phi (b.exponent s)
  rw [b.pairing_exponent] at hm
  unfold NormalPair.movingPairing at hm
  unfold NormalPair.lap at hs
  rw [hm, hs] at h
  unfold test NormalPair.lap
  rw [h, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl

end PCF.ContinuationEstimates.Static.Potential.GradientWeight
