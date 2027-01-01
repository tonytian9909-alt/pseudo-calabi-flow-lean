module

public import Kahler.RelativeBochner
import Mathlib.Tactic.Ring

/-! # Quadratic exponents in a common Kähler frame

For arbitrary real coefficients ℓ and δ we differentiate
−ℓφ + φ² + δF² in space. These identities require no curvature
bounds, velocity equation or choice of the coefficients.
-/
@[expose] public section
noncomputable section
namespace Kahler.QuadraticWeight
open ComplexHessian ScalarHessian Filter
open scoped ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) (l δ : ℝ)

/-- Complex-valued representation of the real exponent on the chart. -/
def exponent (y : E) : ℂ :=
  ((-l : ℝ) : ℂ)*s.phi y + s.phi y*s.phi y + (δ:ℂ)*(s.F y*s.F y)

private theorem real_phi : ∀ᶠ y in 𝓝 s.x, conj (s.phi y) = s.phi y :=
  Eventually.of_forall fun y => by rw [NormalPair.phi, map_sub, s.real, s.baseReal]

theorem smooth_exponent : ContDiffAt ℝ 2 (exponent s l δ) s.x := by
  have h : ContDiffAt ℝ 2 s.phi s.x := s.smooth_phi.of_le (by norm_num)
  exact ((contDiffAt_const.mul h).add (h.mul h)).add
    (contDiffAt_const.mul (s.smooth_F.mul s.smooth_F))

theorem real_exponent : ∀ᶠ y in 𝓝 s.x, conj (exponent s l δ y) = exponent s l δ y := by
  filter_upwards [real_phi s, s.real_F] with y hy hf
  simp only [exponent, map_add, map_mul, Complex.conj_ofReal, hy, hf]

theorem exponent_re :
    (exponent s l δ s.x).re = -l*(s.phi s.x).re + (s.phi s.x).re^2 + δ*(s.F s.x).re^2 := by
  simp only [exponent, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    Complex.conj_eq_iff_im.mp (real_phi s).self_of_nhds,
    Complex.conj_eq_iff_im.mp s.real_F.self_of_nhds, mul_zero, sub_zero, sq]

theorem dz_exponent (i : ι) :
    s.component (exponent s l δ) i s.x =
      (2*(s.phi s.x).re-l) • s.component s.phi i s.x +
      (2*δ*(s.F s.x).re) • s.component s.F i s.x := by
  have dp := s.smooth_phi.differentiableAt (by norm_num)
  have df := s.smooth_F.differentiableAt (by norm_num)
  have dl := dp.const_mul ((-l:ℝ):ℂ)
  have dh := df.fun_mul df
  unfold NormalPair.component exponent
  rw [dz_eq, dir_add _ _ _ (dl.fun_add (dp.fun_mul dp)) (dh.const_mul δ),
    dir_add _ _ _ dl (dp.fun_mul dp), dir_mul _ _ _ dp dp]
  have lin {U : E → ℂ} (a : ℂ) (du : DifferentiableAt ℝ U s.x) :
      dir (s.X i) (s.Y i) (-Complex.I) (fun y => a * U y) s.x =
        a * dir (s.X i) (s.Y i) (-Complex.I) U s.x := by
    simpa only [zero_mul, add_zero] using
      dir_linear (s.X i) (s.Y i) (-Complex.I) a 0 du du
  rw [lin _ dp, lin _ dh, dir_mul _ _ _ df df]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.conj_eq_iff_re.mp (real_phi s).self_of_nhds,
    Complex.conj_eq_iff_re.mp s.real_F.self_of_nhds]
  ring

theorem lap_exponent :
    s.lap (exponent s l δ) =
      (2*(s.phi s.x).re-l)*(Fintype.card ι - Wedge.trace s.w) +
      2*δ*(s.F s.x).re*s.lap s.F +
      2*s.movingPairing s.phi s.phi + 2*δ*s.movingPairing s.F s.F := by
  have p : ContDiffAt ℝ 2 s.phi s.x := s.smooth_phi.of_le (by norm_num)
  have f := s.smooth_F
  have q := (contDiffAt_const (c := ((-l:ℝ):ℂ)) |>.mul p).add (p.mul p)
  have h₁ := lap_linear s.X s.Y s.w (-l) 1 p (p.mul p)
  have h₂ := lap_linear s.X s.Y s.w 1 δ q (f.mul f)
  simp only [Complex.ofReal_one, one_mul] at h₁ h₂
  have hp := s.lap_phi
  unfold NormalPair.lap at hp
  unfold NormalPair.lap NormalPair.movingPairing exponent
  rw [h₂, h₁, lap_mul _ _ _ p p (real_phi s) (real_phi s),
    lap_mul _ _ _ f f s.real_F s.real_F, hp]
  ring

end Kahler.QuadraticWeight
