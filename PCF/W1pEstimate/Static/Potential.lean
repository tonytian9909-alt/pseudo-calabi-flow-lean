module

public import Kahler.QuadraticAbsorption
public import Kahler.Moment
public import PCF.W1pEstimate.Static.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Spatial pressure terms in the tests for |∇φ|² and n + Δφ

Cheng–Tian, arXiv:2603.19405v1, pp. 19–20 and 25–27. Each inequality
is divided by p. All integrals use the moving volume. G denotes the
weighted Dirichlet energy ∫uᵖ⁻² |∇_φ u|². The input consists of the
signed integration-by-parts identities and Gram bounds on their terms.
In particular no time derivative estimate is assumed here.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open MeasureTheory

variable {p S L C G M Y U Z X Q T c ε : ℝ}

/-- (4.48)–(4.50). Z = 2∫uᵖ⁻¹ eᴴ ∇φ·∇P, U′ = ∫uᵖ⁻¹ᐟ², U = ∫uᵖ,
M = ∫uᵖ⁻¹ eᴴ(n+Δφ), Y = ∫uᵖ |∇_φ(F+H)|². The bound on the
mollified part uses L = C₃/r. S bounds |P−Ṕ|. -/
structure GradientTest (n p S L G M Y U' U Z : ℝ) where
  smooth : ℝ
  du : ℝ
  lap : ℝ
  drift : ℝ
  energy : 0 ≤ G
  trace : 0 ≤ M
  driftEnergy : 0 ≤ Y
  parts : Z = smooth - 2*(p-1)*du - 2*lap - 2*drift
  mollified : smooth ≤ L*U'
  pairDu : du^2 ≤ G * (S^2*M)
  lapBound : -lap ≤ S*M + n/2*S*U
  pairDrift : drift^2 ≤ M * (S^2*Y)

/-- (4.51)–(4.54). This keeps the quarter of M spent on the drift. -/
theorem GradientTest.bound {n U' : ℝ} (h : GradientTest n p S L G M Y U' U Z) (hp : 1 < p) :
    Z ≤ (p-1)/4*G + L*U' + (4*(p-1)*S^2 + 2*S + 1/4)*M + 4*S^2*Y + n*S*U := by
  have h₁ := Kahler.gram_young (-2) (by norm_num : (0:ℝ) < 1/4) h.energy
    (mul_nonneg (sq_nonneg S) h.trace) h.pairDu
  have h₂ := Kahler.gram_young (-2) (by norm_num : (0:ℝ) < 1/4) h.trace
    (mul_nonneg (sq_nonneg S) h.driftEnergy) h.pairDrift
  linarith only [h.parts, h.mollified, h.lapBound, h₂,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp.le)]

/-- (4.87). Z = ∫uᵖ⁻¹ eᴴ ΔP. The three energies X, Y and Q are
the integrals of uᵖ times the moving gradient squares of φ, F and P.
C bounds the coefficients of ∇φ and ∇F in ∇(H+F). -/
structure LaplacianTest (p C G X Y Q Z : ℝ) where
  du : ℝ
  phi : ℝ
  density : ℝ
  energy : 0 ≤ G
  phiEnergy : 0 ≤ X
  densityEnergy : 0 ≤ Y
  pressureEnergy : 0 ≤ Q
  parts : Z = -(p-1)*du - phi - density
  pairDu : du^2 ≤ G*Q
  pairPhi : phi^2 ≤ X * (C^2*Q)
  pairDensity : density^2 ≤ Y * (C^2*Q)

/-- (4.88)–(4.90). The two ε terms are charged to separate energies. -/
theorem LaplacianTest.bound (h : LaplacianTest p C G X Y Q Z) (hp : 1 < p) (hε : 0 < ε) :
    Z ≤ (p-1)/4*G + ε*(X+Y) + (C^2/ε + 4*(p-1))*Q := by
  have h₁ := Kahler.gram_young (-1) (by norm_num : (0:ℝ) < 1/4)
    h.energy h.pressureEnergy h.pairDu
  have hQ := mul_nonneg (sq_nonneg C) h.pressureEnergy
  have h₂ := Kahler.gram_young (-1) hε h.phiEnergy hQ h.pairPhi
  have h₃ := Kahler.gram_young (-1) hε h.densityEnergy hQ h.pairDensity
  have h₄ : (-1:ℝ)^2/(4*ε)*(C^2*Q) = (C^2/ε)*Q/4 := by field_simp
  rw [h₄] at h₂ h₃
  have hs := sub_nonneg.mpr hp.le
  linarith only [h.parts, h₂, h₃, mul_le_mul_of_nonneg_left h₁ hs,
    mul_nonneg hs h.pressureEnergy,
    mul_nonneg (div_nonneg (sq_nonneg C) hε.le) h.pressureEnergy]

/-- (4.93) with the constant displayed. W denotes eᴴ. This is the
version after dividing by p, so the additive cost is Bᵖ times the volume. -/
theorem lower_moment {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [CompactSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {u W : M → ℝ} {B : ℝ} (hp : 1 < p) (hb : 0 ≤ B)
    (cu : Continuous u) (cw : Continuous W) (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, W x ≤ B) :
    (∫ x, u x ^ (p-1) * W x ∂μ) ≤ Kahler.moment μ p u + μ.real Set.univ * B ^ p := by
  have hi := Kahler.integrable_pow (μ := μ) cu (zero_le_one.trans hp.le)
  have hj : Integrable (fun _ : M => B ^ p) μ := integrable_const _
  have cc := (cu.rpow_const (p := p-1) (fun _ => .inr (sub_nonneg.mpr hp.le))).mul cw
  have hk : Integrable (fun x => u x ^ (p-1) * W x) μ :=
    cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono hk (hi.add hj)
  simp only [Pi.add_apply] at hm
  rw [integral_add hi hj, integral_const, smul_eq_mul] at hm
  apply hm
  intro x
  have hx := Kahler.young_linear (sub_nonneg.mpr hp.le) zero_le_one zero_le_one
    zero_le_one (show (1:ℝ) ≤ 1*1 by norm_num) (hu x) hb
  rw [sub_add_cancel, Real.one_rpow, one_mul, one_mul, one_mul, one_mul] at hx
  exact (mul_le_mul_of_nonneg_left (hw x) (Real.rpow_nonneg (hu x) _)).trans hx

/-- (4.96). The first bound is the metric comparison for gradients,
the second one follows from the background mollification estimate. -/
theorem moving_gradient {g b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hbL : b ≤ L)
    (h : g^2 ≤ T*b^2) : g ≤ L * Real.sqrt T := by
  apply le_of_sq_le_sq _ (mul_nonneg (hb.trans hbL) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hT, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbL 2) hT)

/-- (4.95)–(4.99). U = ∫uᵖ and T = ∫uᵖ tr_φ ω₀. The mollification
cost L is C₇/r, and |Δ_φ P| ≤ C(1+tr_φ ω₀). Differentiating uᵖ gives
p uᵖ⁻¹ in the last integration by parts. We keep p instead of the p−1
printed in (4.99), adjusting the smallness condition accordingly. -/
structure PressureTest (p S L C G T U Q : ℝ) where
  smooth : ℝ
  lap : ℝ
  du : ℝ
  energy : 0 ≤ G
  trace : 0 ≤ T
  moment : 0 ≤ U
  pressureEnergy : 0 ≤ Q
  parts : Q = smooth - lap - p*du
  pairSmooth : smooth^2 ≤ Q * (L^2*T)
  lapBound : -lap ≤ C*S*(T+U)
  pairDu : du^2 ≤ G * (S^2*Q)

/-- The two Young splittings in (4.97) and (4.99), before absorption. -/
theorem PressureTest.before_absorption (h : PressureTest p S L C G T U Q)
    (hp : 1 < p) (hc : 0 < c) :
    Q ≤ L^2*T + 2*C*S*(T+U) + (p-1)/(8*c)*G + 8*c*p^2/(p-1)*S^2*Q := by
  have h₁ := Kahler.complete_square zero_lt_one h.pressureEnergy
    (mul_nonneg (sq_nonneg L) h.trace) h.pairSmooth
  have hp' := sub_pos.mpr hp
  have h₂ := Kahler.gram_young (-p) (by positivity : 0 < (p-1)/(16*c))
    h.energy (mul_nonneg (sq_nonneg S) h.pressureEnergy) h.pairDu
  have e₁ : (-p)^2/(4*((p-1)/(16*c))) = 4*c*p^2/(p-1) := by field_simp; ring
  rw [e₁] at h₂
  have e₂ : (p-1)/(8*c) = 2*((p-1)/(16*c)) := by field_simp; ring
  have e₃ : 8*c*p^2/(p-1) = 2*(4*c*p^2/(p-1)) := by ring
  rw [e₂, e₃]
  linarith only [h.parts, h.lapBound, h₁, h₂]

/-- (4.100)–(4.102). The small factor is scalar and uniform in space. -/
theorem PressureTest.bound (h : PressureTest p S L C G T U Q)
    (hp : 1 < p) (hc : 0 < c) (hs : 8*c*p^2/(p-1)*S^2 ≤ 1/2) :
    c*Q ≤ (2*c*L^2 + 4*c*C*S)*(T+U) + (p-1)/4*G := by
  have h₁ := h.before_absorption hp hc
  have h₂ : Q/2 ≤ L^2*T + 2*C*S*(T+U) + (p-1)/(8*c)*G := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hs h.pressureEnergy]
  have he : c*((p-1)/(8*c)) = (p-1)/8 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ hc.le, congrArg (fun x => x*G) he,
    mul_nonneg (mul_nonneg hc.le (sq_nonneg L)) h.moment]

/-- Choose the tolerance before the modulus and radius, simultaneously
for (4.56), (4.57) and the pressure absorption above. D bounds the
drift energy by a multiple of the available gradient energies. The
constants p, c and D must already be fixed at this step. -/
theorem uniform_tolerance (p c D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 2*δ →
      4*(p-1)*s^2 + 2*s < 1/4 ∧ 4*s^2*D ≤ 1 ∧ 8*c*p^2/(p-1)*s^2 ≤ 1/2 := by
  let f (s : ℝ) := max (4*(p-1)*s^2 + 2*s) (max (4*s^2*D) (8*c*p^2/(p-1)*s^2))
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.mul (continuous_id'.pow 2)).add
      (continuous_const.mul continuous_id')).max
      (((continuous_const.mul (continuous_id'.pow 2)).mul continuous_const).max
        (continuous_const.mul (continuous_id'.pow 2)))
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0))
    (1/4) (by norm_num)
  refine ⟨d/4, by positivity, ?_⟩
  intro s hs₀ hle
  have hs : dist s 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs₀]
    linarith
  have hsmall := h hs
  rw [Real.dist_eq, show f 0 = 0 by simp [f], sub_zero] at hsmall
  obtain ⟨h₁, h₂₃⟩ := max_lt_iff.mp (lt_of_le_of_lt (le_abs_self _) hsmall)
  obtain ⟨h₂, h₃⟩ := max_lt_iff.mp h₂₃
  exact ⟨h₁, h₂.le.trans (by norm_num), h₃.le.trans (by norm_num)⟩

theorem choose_tolerance (p c D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, Modulus w → ∀ r₀ : ℝ, 0 < r₀ →
      ∃ r ∈ Set.Ioo 0 r₀, let s := δ + w r
        4*(p-1)*s^2 + 2*s < 1/4 ∧ 4*s^2*D ≤ 1 ∧ 8*c*p^2/(p-1)*s^2 ≤ 1/2 := by
  obtain ⟨δ, hδ, small⟩ := uniform_tolerance p c D
  refine ⟨δ, hδ, ?_⟩
  intro w hw r₀ hr₀
  obtain ⟨r, hr, hwr⟩ := hw.radius hδ hr₀
  exact ⟨r, hr, small _ (add_nonneg hδ.le (hw.nonneg r hr.1.le)) (by linarith)⟩

end PCF.ContinuationEstimates.Static.Potential
