module

public import Kahler.VolumeDerivative
public import PCF.W1pEstimate.Evolution.GradientLocal
public import PCF.W1pEstimate.Static.GradientPotential
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local flow inequality from two potentials and time derivatives

Use the moving Laplacian of the background gradient computed on one
slice. The time hypotheses record the velocity, its spatial derivative
and the evolution of the log volume ratio at the base point.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential
open Kahler Static.Potential
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure GradientCurve (s : NormalPair (Fin n) E) (P : E → ℂ) (t R₀ τ : ℝ) where
  φ : ℝ → E → ℂ
  F : ℝ → E → ℂ
  at_phi : φ t = s.phi
  at_F : F t = s.F
  velocity : HasDerivAt (fun r => (φ r s.x).re) ((s.F s.x).re + (P s.x).re) t
  component : ∀ i, HasDerivAt (fun r => s.component (φ r) i s.x)
    (s.component s.F i s.x + s.component P i s.x) t
  volume : HasDerivAt (fun r => (F r s.x).re) (s.lap s.F + (R₀-τ)) t

namespace GradientCurve
variable {s : NormalPair (Fin n) E} {P : E → ℂ} {t R₀ τ : ℝ}
  (c : GradientCurve s P t R₀ τ) (b : GradientWeight) (K : ℝ)

/-- Joint C² regularity and the velocity equation in a neighborhood
supply the derivative of every gradient component. -/
def of_flow (φ F : ℝ → E → ℂ) (at_phi : φ t = s.phi) (at_F : F t = s.F)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry φ) (t,s.x))
    (dp : DifferentiableAt ℝ P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => φ r y) (s.F y + P y) t)
    (volume : HasDerivAt (fun r => (F r s.x).re) (s.lap s.F + (R₀-τ)) t) :
    GradientCurve s P t R₀ τ where
  φ := φ
  F := F
  at_phi := at_phi
  at_F := at_F
  velocity := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t flow.self_of_nhds
    exact h
  component i := by
    have h := ComplexHessian.hasDerivAt_dz (v := fun y => s.F y + P y)
      smooth flow (s.X i) (s.Y i)
    unfold NormalPair.component
    rw [ComplexHessian.dz_eq, ← ScalarHessian.dir_add _ _ _
      (s.smooth_F.differentiableAt (by norm_num)) dp, ← ComplexHessian.dz_eq]
    exact h
  volume := volume

/-- Build all time derivatives directly from the local potential curve,
the velocity equation and the spatial Poisson equation. -/
def of_velocity {u : ℝ → E → ℂ} (at_u : u t = s.u)
    (smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hp : ContDiffAt ℝ 2 P s.x)
    (flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t)
    (poisson : s.lap P = R₀ - τ) :
    GradientCurve s P t R₀ τ := by
  refine of_flow (fun r y => u r y - s.b y) (s.logRatio u)
    (by rw [at_u]; rfl) (by unfold NormalPair.logRatio; rw [at_u]; rfl)
    ?_ (hp.differentiableAt (by norm_num)) ?_ ?_
  · have hb : ContDiffAt ℝ 2 (s.b ∘ Prod.snd) (t,s.x) :=
      (s.baseSmooth.of_le (by norm_num)).comp (t,s.x) contDiffAt_snd
    exact (smooth.of_le (by norm_num)).sub hb
  · filter_upwards [flow] with y hy
    exact hy.sub_const (s.b y)
  · have h := s.d_logRatio (v := fun y => s.F y + P y) smooth at_u flow
    have hl := ScalarHessian.lap_linear s.X s.Y s.w 1 1 s.smooth_F hp
    simp only [Complex.ofReal_one, one_mul] at hl
    rw [← poisson]
    unfold NormalPair.lap at h ⊢
    rw [hl] at h
    exact h

def gradient (r : ℝ) := (s.normSq (c.φ r) s.x).re
def exponent (r : ℝ) := b.H (c.φ r s.x).re (c.F r s.x).re
def test (r : ℝ) := Real.exp (c.exponent b r) * (c.gradient r + K)

theorem d_gradient :
    HasDerivAt c.gradient (2*s.normalPairing s.phi s.F + 2*s.normalPairing s.phi P) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (c.component i).norm_sq
  simp only [c.at_phi, inner_add_right, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold gradient
  simp only [s.normSq_re]
  exact h

def dH :=
  (2*(s.phi s.x).re-b.lam)*((s.F s.x).re+(P s.x).re) +
  2*b.δ*(s.F s.x).re*(s.lap s.F + (R₀-τ))

theorem d_exponent : HasDerivAt (c.exponent b) (dH (s := s) (P := P) (R₀ := R₀) (τ := τ) b) t := by
  have h := ((c.velocity.const_mul (-b.lam)).add (c.velocity.pow 2)).add
    ((c.volume.pow 2).const_mul b.δ)
  simp only [c.at_phi, c.at_F, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  unfold dH
  convert h using 1
  · rfl
  · ring

theorem d_test :
    deriv (c.test b K) t = Real.exp (b.H (s.phi s.x).re (s.F s.x).re) *
      ((dH (s := s) (P := P) (R₀ := R₀) (τ := τ) b) * ((s.normSq s.phi s.x).re+K) +
      2*s.normalPairing s.phi s.F + 2*s.normalPairing s.phi P) := by
  have h := ((c.d_exponent b).exp.mul (c.d_gradient.add_const K)).deriv
  simp only [exponent, gradient, c.at_phi, c.at_F, Pi.mul_def] at h
  unfold test exponent gradient
  rw [h]
  ring

theorem bochner {R : ℝ} (hr : s.curvatureLower R) :
    deriv c.gradient t - s.lap (s.normSq s.phi) ≤
      2*s.normalPairing s.phi P + R*Wedge.trace s.w*(s.normSq s.phi s.x).re -
      s.relativePure s.phi - Wedge.trace s.a + 2*n := by
  have h := s.relative_bochner_lower hr
  rw [Fintype.card_fin] at h
  rw [c.d_gradient.deriv]
  linarith only [h]

def operator :=
  (deriv (c.test b K) t - s.lap (b.test s K)) /
    Real.exp (b.H (s.phi s.x).re (s.F s.x).re)

private theorem product :
    c.operator b K = (deriv (c.exponent b) t - s.lap (b.exponent s) -
      s.movingPairing (b.exponent s) (b.exponent s)) * ((s.normSq s.phi s.x).re+K) +
      (deriv c.gradient t - s.lap (s.normSq s.phi)) +
      (2*(-s.pureCross (b.exponent s)) -
      2*((2*(s.phi s.x).re-b.lam)*(s.normSq s.phi s.x).re +
      2*b.δ*(s.F s.x).re*s.normalPairing s.F s.phi - s.movingPairing (b.exponent s) s.phi)) := by
  rw [operator, sub_div, b.lap_test, c.d_test, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    (c.d_exponent b).deriv, c.d_gradient.deriv]
  ring

private theorem source :
    deriv (c.exponent b) t - s.lap (b.exponent s) =
      (2*(s.phi s.x).re-b.lam)*((s.F s.x).re+(P s.x).re-n+Wedge.trace s.w) +
      2*b.δ*(s.F s.x).re*(R₀-τ) - 2*s.movingPairing s.phi s.phi -
      2*b.δ*s.movingPairing s.F s.F := by
  rw [(c.d_exponent b).deriv, b.lap_exponent s, Fintype.card_fin, dH]
  ring

/-- Lemma 4.9 at a point, before multiplication by the energy test.
The trace, Gram and Bochner inputs are obtained from the potentials.
The signed ΔF part of the time derivative of the volume is handled
in the separate integral estimate. -/
theorem local_estimate {P₀ m : ℝ}
    (ha : |(s.phi s.x).re| ≤ b.A) (hf : |(s.F s.x).re| ≤ b.B)
    (hp : |(P s.x).re| ≤ P₀) (hn : 0 < n) (hm : 1 ≤ m) (hk : 2 ≤ K)
    (hr : |τ| ≤ b.ric*Wedge.trace s.w) (hcurv : s.curvatureLower b.R) :
    c.operator b K + ((R₀-τ)/m)*((s.normSq s.phi s.x).re+K) ≤
      2*s.normalPairing s.phi P - Wedge.trace s.a/2 + ((s.normSq s.phi s.x).re+K) *
      (linearCost b P₀ R₀ n + b.gain n * K^((n:ℝ)⁻¹) - s.movingPairing s.phi s.phi -
        b.δ*s.movingPairing s.F s.F - b.damping n *
        (Real.exp (b.H (s.phi s.x).re (s.F s.x).re)*((s.normSq s.phi s.x).re+K))^((n:ℝ)⁻¹)) := by
  have hg : 0 ≤ (s.normSq s.phi s.x).re := by
    rw [s.normSq_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ Wedge.trace s.w := Finset.sum_nonneg fun k _ => s.w_nonneg k
  exact gradient_local b ha hf hp (by exact_mod_cast hn) hm hr hg hk s.referenceTrace_nonneg ht
    (s.movingPairing_nonneg (b.exponent s)) (s.movingPairing_nonneg _) (s.movingPairing_nonneg _)
    (s.relativePure_nonneg _) (c.product b K) (c.source b)
    (b.gain_of_potentials s hn hf) (c.bochner hcurv)
    (s.normalPairing_moving s.F s.phi) (s.movingPairing_gram (b.exponent s) s.phi)
    (by rw [neg_sq]; exact s.pureCross_sq_le _)

end GradientCurve
end PCF.ContinuationEstimates.Potential
