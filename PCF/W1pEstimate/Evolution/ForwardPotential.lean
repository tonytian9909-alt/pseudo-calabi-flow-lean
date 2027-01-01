module

public import Kahler.ForwardTime
public import PCF.W1pEstimate.Static.ForwardWeight
public import PCF.W1pEstimate.Evolution.GradientPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted forward trace from local potentials (4.111)–(4.120)

We use δ₀ = δ₁ = 1 as in the trace test. The exponent, all Laplacians
and the pointwise losses are evaluated at one spatial point. Only the
time derivatives require the local curve and the flow equations.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential.Forward
open Kahler Static.Potential Filter
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair (Fin n) E) (l : ℝ)

variable (u : ℝ → E → ℂ) (t : ℝ)

/-- This uses the log ratio of the determinants of the two actual metrics. -/
def weight (r : ℝ) := H l (u r s.x - s.b s.x).re (s.logRatio u r s.x).re

def test (r : ℝ) := Real.exp (weight s l u r) * s.forwardAt u r

def operator :=
  (deriv (test s l u) t - s.lap (s.forwardTest (exponent s l))) /
    Real.exp (H l (s.phi s.x).re (s.F s.x).re)

variable {u t} {P : E → ℂ} {R₀ : ℝ}

theorem weight_at (at_u : u t = s.u) :
    weight s l u t = H l (s.phi s.x).re (s.F s.x).re := by
  unfold weight NormalPair.logRatio
  rw [at_u]
  rfl

theorem test_at (at_u : u t = s.u) :
    test s l u t = (s.forwardTest (exponent s l) s.x).re := by
  rw [test, weight_at s l at_u, s.forwardAt_eq at_u, ← exponent_re s l,
    NormalPair.forwardTest]
  conv_rhs =>
    rw [← Complex.conj_eq_iff_re.mp (real_exponent s l).self_of_nhds,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul, s.S_re]

theorem d_weight (at_u : u t = s.u)
    (smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hp : ContDiffAt ℝ 2 P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t)
    (poisson : s.lap P = R₀ - s.traceRicci) :
    HasDerivAt (weight s l u)
      ((2*(s.phi s.x).re-l)*((s.F s.x).re+(P s.x).re) +
        2*(s.F s.x).re*(s.lap s.F + (R₀-s.traceRicci))) t := by
  let c := GradientCurve.of_velocity at_u smooth hp flow poisson
  have h := ((c.velocity.const_mul (-l)).add (c.velocity.pow 2)).add (c.volume.pow 2)
  simp only [c.at_phi, c.at_F, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  convert h using 1
  · rfl
  · ring

theorem d_trace
    (smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hp : ContDiffAt ℝ 2 P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t) :
    HasDerivAt (s.forwardAt u) (s.normalLap s.F + s.normalLap P) t := by
  have h := s.d_forwardAt (v := fun y => s.F y + P y) smooth flow
  have hl := ScalarHessian.lap_linear s.X s.Y (fun _ => 1) 1 1 s.smooth_F hp
  simp only [Complex.ofReal_one, one_mul] at hl
  unfold NormalPair.normalLap at h ⊢
  rwa [hl] at h

theorem product (at_u : u t = s.u)
    (dh : DifferentiableAt ℝ (weight s l u) t)
    (ds : DifferentiableAt ℝ (s.forwardAt u) t) :
    let f := s.forwardFrame (exponent s l)
    operator s l u t = (deriv (weight s l u) t - s.lap (exponent s l) - f.gradSq)*f.trace +
      (deriv (s.forwardAt u) t - s.lap s.S) - 2*f.cross := by
  have h := (dh.hasDerivAt.exp.mul ds.hasDerivAt).deriv
  have hd : deriv (test s l u) t = Real.exp (H l (s.phi s.x).re (s.F s.x).re) *
      (deriv (weight s l u) t * (s.forwardFrame (exponent s l)).trace +
        deriv (s.forwardAt u) t) := by
    unfold test
    simp only [Pi.mul_def, weight_at s l at_u, s.forwardAt_eq at_u] at h
    rw [h]
    change _ = _ * (_ * Wedge.trace s.a + _)
    ring
  dsimp only
  rw [operator, sub_div, hd, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    ← exponent_re s l, s.lap_forwardTest _ (smooth_exponent s l) (real_exponent s l)]
  ring

variable (b : GradientWeight) {P₀ : ℝ}

/-- The trace weight has its own λ. Only the bounds A, B, ric and R
are shared with the earlier gradient estimate. -/
def sourceCost (P₀ R₀ n : ℝ) := (l+2*b.A)*(b.B+P₀+n) + 2*b.B*|R₀|

theorem weight_bound
    (hw : HasDerivAt (weight s l u)
      ((2*(s.phi s.x).re-l)*((s.F s.x).re+(P s.x).re) +
        2*(s.F s.x).re*(s.lap s.F + (R₀-s.traceRicci))) t)
    (ha : |(s.phi s.x).re| ≤ b.A) (hf : |(s.F s.x).re| ≤ b.B)
    (hp : |(P s.x).re| ≤ P₀)
    (hr : ∀ i, |(s.ricci s.g₀ i i).re| ≤ b.ric) (hl : 0 ≤ l) :
    deriv (weight s l u) t - s.lap (exponent s l) ≤ sourceCost l b P₀ R₀ n -
      (l-(2*b.A+2*b.B*b.ric))*Wedge.trace s.w -
      2*s.movingPairing s.phi s.phi - 2*s.movingPairing s.F s.F := by
  have hφ : |2*(s.phi s.x).re-l| ≤ l+2*b.A := abs_le.mpr
    ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
  have h₁ : (2*(s.phi s.x).re-l)*((s.F s.x).re+(P s.x).re-n) ≤
      (l+2*b.A)*(b.B+P₀+n) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hφ ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hf hp)) (abs_of_nonneg (Nat.cast_nonneg n)).le))
      (abs_nonneg _) ((abs_nonneg _).trans hφ)
  have h₂ : 2*(s.F s.x).re*(R₀-s.traceRicci) ≤ 2*b.B*(|R₀| + b.ric*Wedge.trace s.w) := by
    have := b.density
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num))
      ((abs_sub _ _).trans (add_le_add le_rfl (s.traceRicci_bound hr)))
      (abs_nonneg _) (by positivity)
  have ht : 0 ≤ Wedge.trace s.w := Finset.sum_nonneg fun k _ => s.w_nonneg k
  rw [hw.deriv, lap_exponent, sourceCost]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right (abs_le.mp ha).2 ht]

/-- The cancellation of Δ₀F leaves Δ₀P, with background scalar
curvature still explicit. There is no time evolution of P in this proof. -/
theorem local_estimate (at_u : u t = s.u)
    (smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hp : ContDiffAt ℝ 2 P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t)
    (poisson : s.lap P = R₀ - s.traceRicci)
    (ha : |(s.phi s.x).re| ≤ b.A) (hf : |(s.F s.x).re| ≤ b.B) (hP : |(P s.x).re| ≤ P₀)
    (hr : ∀ i, |(s.ricci s.g₀ i i).re| ≤ b.ric) (hcurv : s.curvatureLower b.R)
    (large : 2*b.A+2*b.B*b.ric+b.R ≤ l/2) :
    operator s l u t ≤ s.normalLap P + s.scalarBase + Wedge.trace s.a *
      (sourceCost l b P₀ R₀ n - l/2*Wedge.trace s.w -
        2*s.movingPairing s.phi s.phi - 2*s.movingPairing s.F s.F) := by
  have dh := d_weight s l at_u smooth hp flow poisson
  have ds := d_trace s smooth hp flow
  have prod := product s l at_u dh.differentiableAt ds.differentiableAt
  have hl : 0 ≤ l := by
    linarith only [large, b.potential, mul_nonneg b.density b.ricci, b.curvature]
  exact laplacian_pointwise (s.forwardFrame (exponent s l)) prod ds.deriv
    (weight_bound s l b dh ha hf hP hr hl) (s.lap_S_lower _ (s.R_lower hcurv)) large

/-- One choice for the two appearances of C₃ in (4.120). -/
def C₃ (P₀ R₀ n : ℝ) := max (n*b.ric) (sourceCost l b P₀ R₀ n)

theorem estimate_at_lam {C₇ C₈ : ℝ} (h₇ : 0 ≤ C₇) (h₈ : 0 ≤ C₈) (p M r : ℝ)
    (at_u : u t = s.u)
    (smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hp : ContDiffAt ℝ 2 P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t)
    (poisson : s.lap P = R₀ - s.traceRicci)
    (ha : |(s.phi s.x).re| ≤ b.A) (hf : |(s.F s.x).re| ≤ b.B) (hP : |(P s.x).re| ≤ P₀)
    (hr : ∀ i, |(s.ricci s.g₀ i i).re| ≤ b.ric) (hcurv : s.curvatureLower b.R) :
    let L := (TraceData.of_bounds b b.R h₇ h₈).lam p M r
    operator s L u t ≤ s.normalLap P + C₃ L b P₀ R₀ n + Wedge.trace s.a *
      (C₃ L b P₀ R₀ n - L/2*Wedge.trace s.w -
        2*s.movingPairing s.phi s.phi - 2*s.movingPairing s.F s.F) := by
  have hs := (abs_le.mp (s.scalarBase_bound hr)).2
  rw [Fintype.card_fin] at hs
  refine (local_estimate s _ b at_u smooth hp flow poisson ha hf hP hr hcurv
    (TraceData.pointwise_reserve b b.R h₇ h₈ p M r)).trans ?_
  exact add_le_add (add_le_add le_rfl (hs.trans (le_max_left _ _)))
    (mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub (sub_le_sub (le_max_right _ _) le_rfl) le_rfl) le_rfl)
      s.referenceTrace_nonneg)

end PCF.ContinuationEstimates.Potential.Forward
