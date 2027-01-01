module

public import PCF.Stability.StabilityDecay
public import Kahler.LinearizedTrace
import Kahler.EntryForm
public import Kahler.TimeIntegral
import Mathlib.Tactic.Linarith

/-! # From spatial formulas to the kinetic energy identity

Here v = ψ̇ and W denotes −Ṗ plus the spatially constant normalization
term. The differentiated pressure equation identifies ΔW with the
divergence of the harmonic Ricci form applied to ∇v. Green's formula for
the two fluxes gives (8.4) with the sign of W already included.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Stability
open Kahler Kahler.TimeIntegral MeasureTheory Set Filter
open scoped Topology

/-- Two pointwise equations before integration. Tensor denotes the
variation of the inverse metric contracted against the gradient of v. -/
structure LocalEvolution (dg lapG gradLap pure mixed ricci tensor pressure : ℝ) : Prop where
  bochner : lapG = 2 * gradLap + pure + mixed + ricci
  metric : dg = tensor + 2 * (gradLap + pressure)

section Chart
open Kahler.ComplexHessian Kahler.MatrixCalculus Matrix
open scoped Matrix.Norms.Operator RealInnerProductSpace ComplexConjugate
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E) {u v : ℝ → E → ℂ} {W : E → ℂ} {t : ℝ}

/-- (8.2) in a fixed chart, including the inverse-matrix term even though
the moving metric is normal at t. -/
theorem normal_evolution (h : u t = s.b)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v t y) t)
    (hv' : ContDiffAt ℝ 2 (Function.uncurry v) (t,s.x))
    (reg : ContDiffAt ℝ 3 (v t) s.x) (hw : DifferentiableAt ℝ W s.x)
    (eq : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => v r y) ((s.complexLap (v t) + W) y) t) :
    LocalEvolution (deriv (s.evolvingNorm u v) t) (s.normalLap (s.normSq (v t)))
      (s.normalPairing (v t) (s.complexLap (v t))) (s.pureEnergy (v t)) (s.mixedEnergy (v t))
      (s.contract (v t) (s.ricci s.g₀)) (-s.contract (v t) (gram s.X s.Y (v t) s.x))
      (s.normalPairing (v t) W) := by
  refine ⟨s.bochner reg, ?_⟩
  rw [(s.d_evolvingNorm h hu hv hv' eq).deriv]
  have add (i : ι) : s.component (s.complexLap (v t) + W) i s.x =
      s.component (s.complexLap (v t)) i s.x + s.component W i s.x := by
    have d := ScalarHessian.grad_linear s.X s.Y 1 1
      ((s.smooth_complexLap reg).differentiableAt one_ne_zero) hw i
    simp only [one_mul] at d
    exact d
  simp only [NormalPair.normalPairing, add, inner_add_right, Finset.sum_add_distrib]

/-- Freeze the velocity at t and vary only the metric in its Laplacian.
This gives the mixed Hessian term without commuting fourth derivatives. -/
theorem frozen_laplacian (h : u t = s.b)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v t y) t)
    (reg : ContDiffAt ℝ 2 (v t) s.x) (real : ∀ y, conj (v t y) = v t y) :
    HasDerivAt (fun r => relativeReal (gram s.X s.Y (u r) s.x) (gram s.X s.Y (v t) s.x))
      (-s.mixedEnergy (v t)) t := by
  have der := relativeReal_deriv (hasDerivAt_gram s.X s.Y hu hv)
    (hasDerivAt_const t (gram s.X s.Y (v t) s.x)) (by rw [h]; exact s.unit_base)
  have id : gram s.X s.Y (u t) s.x = 1 := by rw [h]; exact s.base
  rw [id, relativeReal, relativePair, inv_one, one_mul, one_mul, mul_one, trace_zero,
    Complex.zero_re, zero_sub] at der
  rw [s.mixedEnergy_eq reg]
  convert der using 2
  simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change ‖metric s.X s.Y (v t) i j s.x‖ ^ 2 =
      (metric s.X s.Y (v t) i j s.x * metric s.X s.Y (v t) j i s.x).re
    rw [← conj_metric s.X s.Y reg real i j, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
/-- Explicit error budget in a unitary frame. An entry bound A on
∂∂̄v costs dimℂ·A. The log-volume derivative costs B. -/
theorem normal_budget {v : E → ℂ} (reg : ContDiffAt ℝ 2 v s.x)
    (real : ∀ y, conj (v y) = v y) {A B d : ℝ}
    (entries : ∀ i j, ‖gram s.X s.Y v s.x i j‖ ≤ A) (vol : |d| ≤ B) :
    |-s.contract v (gram s.X s.Y v s.x)| + |(s.normSq v s.x).re * d| ≤
      (Fintype.card ι * A + B) * (s.normSq v s.x).re := by
  have herm : (gram s.X s.Y v s.x).IsHermitian := by
    ext i j
    exact conj_metric s.X s.Y reg real j i
  obtain ⟨lo, hi⟩ := entry_form_bounds herm entries
  have a := s.contract_nonneg v lo
  have b := s.contract_nonneg v hi
  have id : (s.normSq v s.x).re = (s.gradientTensor v s.x).trace.re := by
    rw [NormalPair.normSq, NormalPair.traceBase, s.inverseBase_eq, mul_one]
  rw [abs_neg, abs_mul, abs_of_nonneg (s.normSq_nonneg v), add_mul, mul_comm B]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left vol (s.normSq_nonneg v))
  rw [id]
  simp only [NormalPair.contract, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul] at a b ⊢
  exact abs_le.mpr ⟨by linarith only [a], by linarith only [b]⟩

end Chart

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {g dg : X → ℝ}

/-- A scalar Green test sufficient for the pressure contraction,
the Laplacian of v, and the Futaki pairing. -/
theorem green_linear {v L p : X → ℝ} (h : Green μ v L p) :
    (∫ x, v x * L x ∂μ) = -∫ x, p x ∂μ := by
  simpa only [one_mul] using!
    h (fun y => y) (fun _ => 1) (fun _ => hasDerivAt_id' _) continuous_const

/-- Vanishing Futaki invariant implies admissibility of the velocity. -/
theorem futaki_pairing {θ L p : X → ℝ} (h : Green μ θ L p)
    (zero : (∫ x, θ x * L x ∂μ) = 0) : (∫ x, p x ∂μ) = 0 :=
  neg_eq_zero.mp ((green_linear h).symm.trans zero)

/-- Regularity and spatial tests at a single smooth time. The volume
measure includes the constant factor 1/V. -/
structure Fields (μ : Measure X) (dg : X → ℝ) where
  v : X → ℝ
  lapV : X → ℝ
  gradLap : X → ℝ
  lapG : X → ℝ
  pure : X → ℝ
  mixed : X → ℝ
  ricci : X → ℝ
  tensor : X → ℝ
  pressure : X → ℝ
  evo : ∀ x, LocalEvolution (dg x) (lapG x) (gradLap x) (pure x) (mixed x)
    (ricci x) (tensor x) (pressure x)
  gradientTest : ∃ u p, Green μ u lapG p
  laplacianTest : Green μ lapV lapV gradLap
  pressureTest : ∃ L, Green μ v L pressure ∧ Green μ v L (fun x => ricci x - tensor x)
  frozen : (∫ x, lapV x * lapV x ∂μ) = ∫ x, mixed x ∂μ
  intGrad : Integrable gradLap μ
  intPure : Integrable pure μ
  intMixed : Integrable mixed μ
  intRicci : Integrable ricci μ
  intTensor : Integrable tensor μ
  intPressure : Integrable pressure μ

namespace Fields
variable (a : Fields μ dg)

theorem harmonic : (∫ x, a.pressure x ∂μ) = (∫ x, a.ricci x ∂μ) - ∫ x, a.tensor x ∂μ := by
  obtain ⟨L, h, k⟩ := a.pressureTest
  rw [← integral_sub a.intRicci a.intTensor]
  exact neg_injective ((green_linear h).symm.trans (green_linear k))

theorem commutation : (∫ x, a.mixed x ∂μ) = (∫ x, a.pure x ∂μ) + ∫ x, a.ricci x ∂μ := by
  obtain ⟨u, p, h⟩ := a.gradientTest
  have eq := h.integral_eq_zero
  have boch := funext (fun x => (a.evo x).bochner)
  have h₁ : Integrable (fun x => 2 * a.gradLap x + a.pure x) μ :=
    (a.intGrad.const_mul 2).add a.intPure
  have h₂ : Integrable (fun x => 2 * a.gradLap x + a.pure x + a.mixed x) μ :=
    h₁.add a.intMixed
  rw [boch, integral_add h₂ a.intRicci, integral_add h₁ a.intMixed,
    integral_add (a.intGrad.const_mul 2) a.intPure, integral_const_mul] at eq
  linarith only [eq, a.frozen, green_linear a.laplacianTest]

/-- The derivative of the integrand, before the moving volume term. -/
theorem evolution : (∫ x, dg x ∂μ) = (∫ x, a.tensor x ∂μ) - (∫ x, a.ricci x ∂μ) -
    (∫ x, a.pure x ∂μ) - (∫ x, a.mixed x ∂μ) + 2 * ∫ x, a.pressure x ∂μ := by
  have metric := funext (fun x => (a.evo x).metric)
  have h₁ : Integrable (fun x => a.gradLap x + a.pressure x) μ :=
    a.intGrad.add a.intPressure
  conv_lhs => rw [metric]
  rw [integral_add a.intTensor (h₁.const_mul 2),
    integral_const_mul, integral_add a.intGrad a.intPressure]
  linarith only [a.commutation, a.frozen, green_linear a.laplacianTest]

end Fields

variable [CompactSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {m : ℝ → Measure X} {I : Set ℝ} {t : ℝ} {G F : ℝ → X → ℝ}

/-- Differentiation inside the moving integral at exponent one.
No sign is required of the integrand. -/
theorem moving_first (a : Moving ν m G F I) (ht : t ∈ interior I) :
    HasDerivAt (fun r => ∫ x, G r x ∂m r)
      ((∫ x, speed G t x ∂m t) + ∫ x, G t x * speed F t x ∂m t) t := by
  simpa only [moment, TimeIntegral.rate, Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
    using a.moment_deriv (p := 1) le_rfl ht

/-- Apply Green to Δᵣv with v fixed at t, for each nearby r. The first
variation of this zero integral yields ∫(Δv)² = ∫|∂∂̄v|². -/
theorem frozen_integral (a : Moving ν m G F I) (ht : t ∈ interior I)
    (green : ∀ᶠ r in 𝓝 t, ∃ u p, Green (m r) u (G r) p)
    (log : speed F t = G t) {mixed : X → ℝ} (change : speed G t = -mixed) :
    (∫ x, G t x * G t x ∂m t) = ∫ x, mixed x ∂m t := by
  have d : HasDerivAt (fun r => ∫ x, G r x ∂m r) 0 t := by
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [green] with r hr
    obtain ⟨u, p, hg⟩ := hr
    exact hg.integral_eq_zero
  have eq := (moving_first a ht).unique d
  simp only [log, change, Pi.neg_apply, integral_neg] at eq
  linarith only [eq]

/-- From local computations and a pointwise error budget to the variation
used in the spectral argument. The kinetic energy need agree with the
moving integral only locally in time. -/
theorem Fields.variation (a : Fields (m t) (speed G t)) [IsFiniteMeasure (m t)]
    (reg : Moving ν m G F I) (ht : t ∈ interior I) {f : ℝ → ℝ} {p b : ℝ}
    (energy : f =ᶠ[𝓝 t] fun r => ∫ x, G r x ∂m r)
    (pure : p = ∫ x, a.pure x ∂m t)
    (small : ∀ x, |a.tensor x| + |G t x * speed F t x| ≤ b * G t x) :
    ∃ d, HasDerivAt f d t ∧ ∃ w : Variation d p, |w.tensor| + |w.volume| ≤ b * f t := by
  subst p
  refine ⟨_, (moving_first reg ht).congr_of_eventuallyEq energy,
    ⟨_, _, _, _, _, congrArg (· + (∫ x, G t x * speed F t x ∂m t)) a.evolution,
      a.harmonic, a.commutation⟩, ?_⟩
  have cg := slice reg.values (interior_subset ht)
  have hg : Integrable (G t) (m t) :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun x => G t x * speed F t x) (m t) :=
    (cg.mul (slice reg.variation ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have le := integral_mono (a.intTensor.abs.add hv.abs) (hg.const_mul b) small
  simp only [Pi.add_apply, integral_add a.intTensor.abs hv.abs, integral_const_mul] at le
  rw [energy.eq_of_nhds]
  exact (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs).trans le

end PCF.ParabolicTheory.Stability
