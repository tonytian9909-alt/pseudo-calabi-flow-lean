module

public import Kahler.LocalBiholomorphism
public import Kahler.CoordinateJacobian
public import Kahler.NormalBochner

/-! # Inverse Jacobians and the scalar log-volume ratio

Rows of the Jacobian correspond to source directions. A common
congruence scales both determinants by the same positive real number.
The principal complex logarithm therefore has no branch correction in
the difference, even before we use the reality of a Kähler potential.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix ComplexHessian MatrixCalculus Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {f g : (ι → ℂ) → ι → ℂ} {p : ι → ℂ}

theorem jac_inverse (hg : DifferentiableAt ℂ g (f p)) (hf : DifferentiableAt ℂ f p)
    (h : g ∘ f =ᶠ[𝓝 p] id) : jac g (f p) = (jac f p)⁻¹ :=
  (Matrix.inv_eq_right_inv (jac_left_inverse hg hf h)).symm

theorem jac_inverse_at (c : LocalBiholomorphism f p) :
    jac c.chart.symm (f p) = (jac f p)⁻¹ :=
  jac_inverse (c.inverse_at.differentiableAt (by norm_num))
    (c.smooth_at.differentiableAt (by norm_num)) c.left_germ

/-- The nonzero determinants on the pullback side already guarantee
that the common Jacobian factor is positive. -/
theorem logDet_sub_congruence {G H G' H' A : Matrix ι ι ℂ}
    (hg : G' = A * G * Aᴴ) (hh : H' = A * H * Aᴴ)
    (hu : G'.det ≠ 0) (hv : H'.det ≠ 0) :
    Complex.log G'.det - Complex.log H'.det = Complex.log G.det - Complex.log H.det := by
  rw [hg, det_congruence] at hu
  rw [hh, det_congruence] at hv
  have ha : 0 < ‖A.det‖^2 := by
    apply lt_of_le_of_ne (sq_nonneg _)
    intro h
    exact left_ne_zero_of_mul hu (by rw [← h, Complex.ofReal_zero])
  rw [hg, hh, det_congruence, det_congruence,
    Complex.log_ofReal_mul ha (right_ne_zero_of_mul hu),
    Complex.log_ofReal_mul ha (right_ne_zero_of_mul hv), add_sub_add_left_eq_sub]

theorem logDet_sub_change {G H G' H' : Matrix ι ι ℂ}
    (m : RealFlux.MetricChange G H G' H') (hg : IsUnit G.det) (hh : IsUnit H.det) :
    Complex.log G'.det - Complex.log H'.det = Complex.log G.det - Complex.log H.det :=
  logDet_sub_congruence m.metric m.background (m.target_unit hg).ne_zero
    ((RealFlux.MetricChange.of_metric m.unit m.background).target_unit hh).ne_zero

variable {r : NormalPair ι (ι → ℂ)} {u b : (ι → ℂ) → ℂ}

/-- A metric statement allows local potentials to differ by pluriharmonic
terms. No particular representatives for the two potentials are needed. -/
theorem F_of_congruence {G H : (ι → ℂ) → Matrix ι ι ℂ}
    (h : ∀ᶠ z in 𝓝 r.x, ∃ A : Matrix ι ι ℂ,
      r.g z = A * G (f z) * Aᴴ ∧ r.g₀ z = A * H (f z) * Aᴴ) :
    r.F =ᶠ[𝓝 r.x] (logDet G - logDet H) ∘ f := by
  filter_upwards [h, (contDiffAt_det r.smooth_g).continuousAt.eventually_ne r.unit_g.ne_zero,
    (contDiffAt_det r.smooth_g₀).continuousAt.eventually_ne r.unit_base.ne_zero]
    with z hz hg hb
  obtain ⟨A, hu, hv⟩ := hz
  exact logDet_sub_congruence hu hv hg hb

/-- Germ equality on the normal chart. The actual derivative requirements
are C², since no derivatives of the resulting scalar are taken here. -/
theorem F_pullback (hX : r.X = X) (hY : r.Y = Y)
    (hf : ContDiffAt ℂ 2 f r.x) (hb : ContDiffAt ℝ 2 b (f r.x))
    (hu : ContDiffAt ℝ 2 u (f r.x))
    (eb : r.b =ᶠ[𝓝 r.x] b ∘ f) (eu : r.u =ᶠ[𝓝 r.x] u ∘ f) :
    r.F =ᶠ[𝓝 r.x] (logDet (gram X Y u) - logDet (gram X Y b)) ∘ f := by
  apply F_of_congruence
  filter_upwards [hf.eventually (by simp),
    hf.continuousAt.eventually (hb.eventually (by simp)),
    hf.continuousAt.eventually (hu.eventually (by simp)),
    eb.eventuallyEq_nhds, eu.eventuallyEq_nhds] with z hφ h₀ h₁ hb' hu'
  rw [NormalPair.g, NormalPair.g₀, hX, hY]
  exact ⟨jac f z, (hol hφ).hessian_of_germ h₁ hu', (hol hφ).hessian_of_germ h₀ hb'⟩

omit [DecidableEq ι] in
/-- Transport an equality on the source to the fixed chart. -/
theorem germ_inverse {T : Type*} {a v : (ι → ℂ) → T} (c : LocalBiholomorphism f p)
    (h : a =ᶠ[𝓝 p] v ∘ f) : v =ᶠ[𝓝 (f p)] a ∘ c.chart.symm := by
  have ht : Tendsto c.chart.symm (𝓝 (f p)) (𝓝 p) := by
    simpa only [c.left_at] using c.inverse_at.continuousAt.tendsto
  filter_upwards [h.comp_tendsto ht, c.right_germ] with y hy he
  exact (congrArg v he.symm).trans hy.symm

theorem jac_inverse_unit (c : LocalBiholomorphism f p) :
    IsUnit (jac c.chart.symm (f p)).det := by
  have e := congrArg Matrix.det (jac_left_inverse
    (c.inverse_at.differentiableAt (by norm_num))
    (c.smooth_at.differentiableAt (by norm_num)) c.left_germ)
  rw [det_mul, det_one] at e
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one e)

theorem gram_inverse {w : (ι → ℂ) → ℂ} (c : LocalBiholomorphism f p)
    (hw : ContDiffAt ℝ 2 w p) (he : w =ᶠ[𝓝 p] u ∘ f) :
    gram X Y u (f p) = jac c.chart.symm (f p) * gram X Y w p * (jac c.chart.symm (f p))ᴴ := by
  have hs : ContDiffAt ℝ 2 w (c.chart.symm (f p)) := by rw [c.left_at]; exact hw
  have hm := (hol (c.inverse_at.of_le (by norm_num))).hessian_of_germ hs (germ_inverse c he)
  rw [c.left_at] at hm
  exact hm

/-- Return to the fixed coordinates with the actual inverse Jacobian.
The common matrix can be reused in the gradient and Hessian tests. -/
def inverseMetricChange (hX : r.X = X) (hY : r.Y = Y)
    (c : LocalBiholomorphism f r.x) (eb : r.b =ᶠ[𝓝 r.x] b ∘ f)
    (eu : r.u =ᶠ[𝓝 r.x] u ∘ f) :
    RealFlux.MetricChange (r.g r.x) (r.g₀ r.x)
      (gram X Y u (f r.x)) (gram X Y b (f r.x)) where
  A := jac c.chart.symm (f r.x)
  unit := jac_inverse_unit c
  metric := by
    rw [NormalPair.g, hX, hY]
    exact gram_inverse c (r.smooth.of_le (by norm_num)) eu
  background := by
    rw [NormalPair.g₀, hX, hY]
    exact gram_inverse c (r.baseSmooth.of_le (by norm_num)) eb

/-- In fixed coordinates the difference of the log determinants is
the normal representative composed with the inverse chart. -/
theorem F_inverse (hX : r.X = X) (hY : r.Y = Y)
    (c : LocalBiholomorphism f r.x) (hb : ContDiffAt ℝ 2 b (f r.x))
    (hu : ContDiffAt ℝ 2 u (f r.x))
    (eb : r.b =ᶠ[𝓝 r.x] b ∘ f) (eu : r.u =ᶠ[𝓝 r.x] u ∘ f) :
    logDet (gram X Y u) - logDet (gram X Y b) =ᶠ[𝓝 (f r.x)] r.F ∘ c.chart.symm :=
  germ_inverse c (F_pullback hX hY (c.smooth_at.of_le (by norm_num)) hb hu eb eu)

/-- The real scalar used for chart integration, complexified again to
apply the Wirtinger rules, has the same germ as the normal representative. -/
theorem F_inverse_real (hX : r.X = X) (hY : r.Y = Y)
    (c : LocalBiholomorphism f r.x) (hb : ContDiffAt ℝ 2 b (f r.x))
    (hu : ContDiffAt ℝ 2 u (f r.x))
    (eb : r.b =ᶠ[𝓝 r.x] b ∘ f) (eu : r.u =ᶠ[𝓝 r.x] u ∘ f) :
    (fun z => ((logDet (gram X Y u) z - logDet (gram X Y b) z).re : ℂ)) =ᶠ[𝓝 (f r.x)]
      r.F ∘ c.chart.symm := by
  apply germ_inverse c
  filter_upwards [F_pullback hX hY (c.smooth_at.of_le (by norm_num)) hb hu eb eu,
    r.real_F] with y he hr
  exact (Complex.conj_eq_iff_re.mp hr).symm.trans (congrArg (fun w : ℂ => (w.re : ℂ)) he)

end Kahler.ComplexCoordinates
