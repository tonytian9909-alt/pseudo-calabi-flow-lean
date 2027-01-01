module

public import PCF.W1pEstimate.Evolution.TimeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gradient balance in fixed local coordinates

Cheng–Tian, Lemma 4.9 from fixed local coordinates.

At a single time each point may use a different normal chart. Only scalar
contractions are required to be continuous. The spatial integration inputs
are Green's formulas for u, F, and the flux exp(H)(P − Ṕ) ∇₀φ. The last
one uses the moving measure, hence its drift is ∇₀(H + F).
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential.Gradient
open Kahler Kahler.TimeIntegral Static.Potential MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

/-- The weight, pressure bound, mean scalar curvature, exponent, shift,
and numerator of the smoothing cost are fixed before choosing r and S. -/
structure Config (n : ℕ) where
  b : GradientWeight
  P₀ : ℝ
  R₀ : ℝ
  p : ℝ
  K : ℝ
  C : ℝ
  dim : 0 < n
  pressure : 0 ≤ P₀
  power : 1 < p
  shift : 2 ≤ K
  cost : 0 ≤ C

variable {n : ℕ} {k : Config n} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t S r : ℝ}

def Config.data (k : Config n) : GradientData :=
  .of_sources k.b k.P₀ k.R₀ n k.p k.K k.C k.pressure
    (by exact_mod_cast k.dim) k.shift k.cost

/-- The drift estimate at a point is independent of the flow and of the
approximating pressure. Contract in the moving metric without changing frames. -/
theorem drift_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : GradientWeight) (s : NormalPair ι E)
    (ha : |(s.phi s.x).re| ≤ b.A) (hf : |(s.F s.x).re| ≤ b.B) :
    s.movingPairing (b.exponent s + s.F) (b.exponent s + s.F) ≤
      b.D * (s.movingPairing s.phi s.phi + b.δ/2 * s.movingPairing s.F s.F) := by
  simp only [NormalPair.movingPairing, Wedge.metric, real_inner_self_eq_norm_sq,
    b.dz_drift, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (b.drift ha hf (s.component s.phi i s.x) (s.component s.F i s.x)) (s.w_nonneg i)).trans ?_
  simp only [NormalPair.component, ScalarHessian.grad]
  exact le_of_eq (by ring)

/-- Coordinates for the moving potential and the approximation Ṕ at time t. -/
structure Fields (k : Config n) (X E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) where
  q : X → TimeChart n E t k.R₀
  a : X → E → ℂ

namespace Fields
variable (f : Fields k X E t)

def s (x : X) := (f.q x).s
def G (x : X) := ((f.s x).normSq (f.s x).phi (f.s x).x).re
def W (x : X) := Real.exp (k.b.H ((f.s x).phi (f.s x).x).re ((f.s x).F (f.s x).x).re)
def T (x : X) := Wedge.trace (f.s x).a
def U (x : X) := k.b.test (f.s x) k.K
def V (x : X) := k.b.exponent (f.s x) + (f.s x).F
def L (x : X) := (f.s x).lap (f.U x)
def D (x : X) := (f.s x).lap (f.s x).F
def A (x : X) := (f.s x).movingPairing (f.U x) (f.U x)
def Y (x : X) := (f.s x).movingPairing (f.s x).F (f.s x).F
def energy (x : X) := (f.s x).movingPairing (f.s x).phi (f.s x).phi
def driftEnergy (x : X) := (f.s x).movingPairing (f.V x) (f.V x)
def J (x : X) := (f.s x).movingPairing (f.U x) (f.s x).F
def du (x : X) := (f.s x).normalPairing (f.U x) (f.s x).phi
def drift (x : X) := (f.s x).normalPairing (f.V x) (f.s x).phi
def e (x : X) := ((f.q x).P (f.s x).x).re - (f.a x (f.s x).x).re
def smooth (x : X) := f.W x * (f.s x).normalPairing (f.s x).phi (f.a x)
def residual (x : X) := f.W x * (f.s x).normalPairing (f.s x).phi ((f.q x).P - f.a x)

theorem W_pos (x : X) : 0 < f.W x := Real.exp_pos _
theorem G_nonneg (x : X) : 0 ≤ f.G x := (f.s x).normSq_nonneg _

theorem split (x : X) (h : DifferentiableAt ℝ (f.a x) (f.s x).x) :
    f.smooth x + f.residual x = f.W x * (f.s x).normalPairing (f.s x).phi (f.q x).P := by
  have hp : DifferentiableAt ℝ (f.q x).P (f.s x).x :=
    (f.q x).pressure.differentiableAt (by norm_num)
  simp only [smooth, residual, NormalPair.normalPairing, (f.s x).component_sub hp h,
    inner_sub_right, Finset.sum_sub_distrib, ← mul_add, add_sub_cancel]

end Fields

variable [MeasurableSpace X] [MetricSpace X] {f : Fields k X E t}
  {v F : ℝ → X → ℝ} {m : Measure X} {N : ℝ}

/-- All spatial regularity here concerns scalar contractions. Smoothness of
the *choice* of normal frame across points would be a stronger condition. -/
structure Regular (f : Fields k X E t) : Prop where
  weight : Continuous f.W
  trace : Continuous f.T
  lap : Continuous f.L
  lapLog : Continuous f.D
  grad : Continuous f.A
  gradLog : Continuous f.Y
  pair : Continuous f.J
  phi : Continuous f.energy
  driftEnergy : Continuous f.driftEnergy
  du : Continuous f.du
  drift : Continuous f.drift
  error : Continuous f.e
  smooth : Continuous f.smooth
  residual : Continuous f.residual

/-- All three Green identities use m, the moving volume on this slice. -/
structure OnSlice (f : Fields k X E t) (m : Measure X) (N : ℝ)
    (v F : ℝ → X → ℝ) (S r : ℝ) : Prop where
  test : ∀ x, (fun j => v j x) =ᶠ[𝓝 t] (f.q x).curve.test k.b k.K
  log : ∀ x, (fun j => F j x) =ᶠ[𝓝 t] (f.q x).log
  moment_eq : N = moment m k.p f.G
  potential : ∀ x, |((f.s x).phi (f.s x).x).re| ≤ k.b.A
  density : ∀ x, |((f.s x).F (f.s x).x).re| ≤ k.b.B
  pressure : ∀ x, |((f.q x).P (f.s x).x).re| ≤ k.P₀
  ricci : ∀ x i, |((f.s x).ricci (f.s x).g₀ i i).re| ≤ k.b.ric
  curvature : ∀ x, (f.s x).curvatureLower k.b.R
  diff : ∀ x, DifferentiableAt ℝ (f.a x) (f.s x).x
  error : ∀ x, |f.e x| ≤ S
  smoothing : ∀ x, ((f.s x).normSq (f.a x) (f.s x).x).re ≤ (k.C/r)^2
  regular : Regular f
  green : Green m (v t) f.L f.A
  logGreen : Green m (v t) f.D f.J
  flux : Green m (v t)
    (fun x => f.residual x + f.W x*f.e x*(f.T x-n) + f.W x*f.e x*f.drift x)
    (fun x => f.W x*f.e x*f.du x)

namespace OnSlice
variable (h : OnSlice f m N v F S r)
include h

theorem value (x : X) : v t x = f.W x * (f.G x + k.K) := by
  have he : v t x = (f.q x).curve.test k.b k.K t := (h.test x).self_of_nhds
  rw [he, GradientCurve.test, GradientCurve.exponent, GradientCurve.gradient,
    (f.q x).curve.at_phi, (f.q x).curve.at_F]
  rfl

theorem shift (x : X) : 2 * f.W x ≤ v t x := by
  rw [h.value, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (k.shift.trans (le_add_of_nonneg_left (f.G_nonneg x)))
    (f.W_pos x).le

theorem pos (x : X) : 0 < v t x := (mul_pos zero_lt_two (f.W_pos x)).trans_le (h.shift x)

theorem comparison (x : X) (Z : E → ℂ) :
    f.W x * (f.s x).normalPairing Z (f.s x).phi ^ 2 ≤
      f.T x * (f.s x).movingPairing Z Z * v t x := by
  have h₀ := (f.s x).movingPairing_nonneg Z
  have h₁ : 0 ≤ f.T x := (f.s x).referenceTrace_nonneg
  have hk : 0 ≤ k.K := zero_le_two.trans k.shift
  rw [h.value]
  refine (mul_le_mul_of_nonneg_left ((f.s x).normalPairing_moving Z (f.s x).phi)
    (f.W_pos x).le).trans ?_
  change f.W x * ((f.s x).movingPairing Z Z * f.G x * f.T x) ≤ _
  linarith only [mul_nonneg (mul_nonneg h₁ h₀) (mul_nonneg (f.W_pos x).le hk)]

theorem smooth_bound (hr : 0 < r) (x : X) :
    2 * (v t x ^ (k.p-1) * f.smooth x) ≤ k.data.C₃/r * v t x ^ (k.p-1/2) := by
  rw [h.value]
  exact k.b.smooth_pair (h.potential x) (h.density x) k.cost hr (f.G_nonneg x) k.shift
    (((f.s x).normalPairing_gram _ _).trans
      (mul_le_mul_of_nonneg_left (h.smoothing x) (f.G_nonneg x)))

theorem spatial (cv : Continuous (v t)) : Spatial m (v t) f.L f.D f.A f.Y f.J where
  values := cv
  nonneg x := (h.pos x).le
  lap := h.regular.lap
  lapLog := h.regular.lapLog
  grad := h.regular.grad
  gradLog := h.regular.gradLog
  pair := h.regular.pair
  energy x := (f.s x).movingPairing_nonneg _
  energyLog x := (f.s x).movingPairing_nonneg _
  gram x := (f.s x).movingPairing_gram _ _
  green := h.green
  logGreen := h.logGreen

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure m]

theorem compare (cv : Continuous (v t)) : N ≤ k.data.factor * moment m k.p (v t) := by
  have cg : Continuous f.G := by
    have he : f.G = fun x => v t x / f.W x - k.K := by
      ext x
      rw [h.value, mul_div_cancel_left₀ _ (f.W_pos x).ne', add_sub_cancel_right]
    rw [he]
    exact (cv.div h.regular.weight (fun x => (f.W_pos x).ne')).sub continuous_const
  have hp := (zero_lt_one.trans k.power).le
  have hi {z : X → ℝ} (c : Continuous z) : Integrable (fun x => z x ^ k.p) m :=
    (c.rpow_const (fun _ => .inr hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [h.moment_eq, moment, moment, ← integral_const_mul]
  refine integral_mono (hi cg) ((hi cv).const_mul _) fun x => ?_
  change f.G x ^ k.p ≤ k.data.factor * v t x ^ k.p
  rw [h.value]
  rw [← one_mul (f.G x ^ k.p)]
  exact k.b.unweight (h.potential x) (h.density x) hp
    (zero_le_two.trans k.shift) (f.G_nonneg x) (Real.one_le_exp k.b.density)

end OnSlice

/-- Upper bound for the heat source including the zeroth-order volume
variation. The remaining volume term is handled by the signed flux. -/
def Fields.source (f : Fields k X E t) (u : X → ℝ) (x : X) : ℝ :=
  2*(f.smooth x + f.residual x) - f.W x*f.T x/2 + k.data.A*u x -
    u x*f.energy x - k.data.δ*(u x*f.Y x) - k.data.c*(u x*u x^((n:ℝ)⁻¹))

omit [MeasurableSpace X] in
theorem Regular.source (a : Regular f) {u : X → ℝ} (cu : Continuous u) (hu : ∀ x, 0 < u x) :
    Continuous (f.source u) :=
  (((((continuous_const.mul (a.smooth.add a.residual)).sub
    ((a.weight.mul a.trace).div_const _)).add (continuous_const.mul cu)).sub
      (cu.mul a.phi)).sub (continuous_const.mul (cu.mul a.gradLog))).sub
        (continuous_const.mul (cu.mul (cu.rpow_const fun x => .inl (hu x).ne')))

theorem OnSlice.source (h : OnSlice f m N v F S r) (x : X) :
    speed v t x - f.L x + ((speed F t x - f.D x)/k.p)*v t x ≤ f.source (v t) x := by
  refine ((f.q x).gradient_source k.b k.K (h.test x) (h.log x) (h.potential x)
    (h.density x) (h.pressure x) k.dim k.power.le k.shift (h.ricci x) (h.curvature x)).trans ?_
  change f.W x * (2*(f.s x).normalPairing (f.s x).phi (f.q x).P - f.T x/2 +
    (f.G x+k.K) * (k.data.A - f.energy x - k.data.δ*f.Y x -
      k.data.c*v t x^((n:ℝ)⁻¹))) ≤ _
  rw [Fields.source, f.split x (h.diff x), h.value]
  exact le_of_eq (by ring)

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure m]

/-- The only loss in the drift integral is D from the fixed weight. -/
theorem OnSlice.drift (h : OnSlice f m N v F S r) (cv : Continuous (v t)) :
    (∫ x, v t x ^ k.p * f.driftEnergy x ∂m) ≤
      k.data.D * ((∫ x, v t x ^ k.p * f.energy x ∂m) +
        k.data.δ/2 * (∫ x, v t x ^ k.p * f.Y x ∂m)) := by
  have hi {z : X → ℝ} (c : Continuous z) : Integrable (fun x => v t x ^ k.p * z x) m :=
    ((cv.rpow_const (fun x => .inl (h.pos x).ne')).mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine k.b.drift_integral (hi h.regular.phi) (hi h.regular.gradLog) (hi h.regular.driftEnergy)
    (fun x => ?_)
  refine (mul_le_mul_of_nonneg_left (drift_energy k.b (f.s x) (h.potential x) (h.density x))
    (Real.rpow_nonneg (h.pos x).le k.p)).trans ?_
  change v t x ^ k.p * (k.b.D * (f.energy x + k.b.δ/2 * f.Y x)) ≤ _
  exact le_of_eq (by ring)

omit [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem source_mul {u : X → ℝ} (f : Fields k X E t) (x : X) (hu : 0 < u x) :
    u x ^ (k.p-1) * f.source u x =
      2 * (u x ^ (k.p-1) * (f.smooth x + f.residual x)) -
      (u x ^ (k.p-1) * (f.W x*f.T x))/2 + k.data.A * u x ^ k.p -
      u x ^ k.p * f.energy x - k.data.δ*(u x ^ k.p * f.Y x) -
      k.data.c * u x ^ (k.p + (n:ℝ)⁻¹) := by
  have he : u x ^ k.p = u x ^ (k.p-1) * u x := by
    rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
  rw [Fields.source, Real.rpow_add hu, he]
  ring

theorem Regular.source_integral (a : Regular f) {u : X → ℝ} (cu : Continuous u)
    (hu : ∀ x, 0 < u x) :
    (∫ x, u x ^ (k.p-1) * f.source u x ∂m) =
      2 * (∫ x, u x ^ (k.p-1) * (f.smooth x + f.residual x) ∂m) -
      (∫ x, u x ^ (k.p-1) * (f.W x*f.T x) ∂m)/2 + k.data.A * moment m k.p u -
      (∫ x, u x ^ k.p * f.energy x ∂m) - k.data.δ * (∫ x, u x ^ k.p * f.Y x ∂m) -
      k.data.c * moment m (k.p + (n:ℝ)⁻¹) u := by
  have hi {z : X → ℝ} (c : Continuous z) : Integrable z m :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cp (p : ℝ) : Continuous fun x => u x ^ p :=
    cu.rpow_const fun x => .inl (hu x).ne'
  have i₁ := (hi ((cp (k.p-1)).mul (a.smooth.add a.residual))).const_mul 2
  have i₂ := (hi ((cp (k.p-1)).mul (a.weight.mul a.trace))).div_const 2
  have i₃ := (hi (cp k.p)).const_mul k.data.A
  have i₄ : Integrable (fun x => u x ^ k.p * f.energy x) m := hi ((cp k.p).mul a.phi)
  have i₅ := (hi ((cp k.p).mul a.gradLog)).const_mul k.data.δ
  have i₆ := (hi (cp (k.p + (n:ℝ)⁻¹))).const_mul k.data.c
  simp only [Pi.mul_apply, Pi.add_apply] at i₁ i₂ i₅
  have i₁₂₃ := (i₁.sub' i₂).add i₃
  rw [Pi.add_def] at i₁₂₃
  simp_rw [fun x => source_mul f x (hu x)]
  rw [integral_sub ((i₁₂₃.sub' i₄).sub' i₅) i₆,
    integral_sub (i₁₂₃.sub' i₄) i₅, integral_sub i₁₂₃ i₄,
    integral_add (i₁.sub' i₂) i₃, integral_sub i₁ i₂, integral_div, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- The complete gradient balance before the scalar absorptions. Neither a
tested inequality nor a derivative of the moment is an input. -/
def OnSlice.balance (h : OnSlice f m N v F S r) (hr : 0 < r) (cv : Continuous (v t))
    (cu : Continuous (speed v t)) (cf : Continuous (speed F t)) :
    GradientBalance k.data n k.p S r (moment m k.p (v t))
      (moment m (k.p+(n:ℝ)⁻¹) (v t)) (moment m (k.p-1/2) (v t))
      (TimeIntegral.rate m k.p (v t) (speed v t) (speed F t)) where
  G := ∫ x, v t x ^ (k.p-2) * f.A x ∂m
  X := ∫ x, v t x ^ k.p * f.energy x ∂m
  Y := ∫ x, v t x ^ k.p * f.Y x ∂m
  Z := 2 * ∫ x, v t x ^ (k.p-1) * (f.smooth x + f.residual x) ∂m
  M := ∫ x, v t x ^ (k.p-1) * (f.W x*f.T x) ∂m
  X' := ∫ x, v t x ^ k.p * f.driftEnergy x ∂m
  balance := .of_green (h.spatial cv) k.power (.inl h.pos) cu cf
  spatial := GradientTest.of_green k.power (Nat.cast_nonneg _) cv h.regular.weight
    h.regular.trace h.regular.error h.regular.grad h.regular.driftEnergy h.regular.du
    h.regular.drift h.regular.smooth h.regular.residual h.pos (fun x => (f.W_pos x).le)
    (fun x => (f.s x).referenceTrace_nonneg) (fun x => (f.s x).movingPairing_nonneg _)
    (fun x => (f.s x).movingPairing_nonneg _) h.shift h.error
    (fun x => h.comparison x (f.U x)) (fun x => h.comparison x (f.V x)) (h.smooth_bound hr) h.flux
  nonneg := integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (h.pos x).le _) ((f.s x).movingPairing_nonneg _)
  phiEnergy := integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (h.pos x).le _) ((f.s x).movingPairing_nonneg _)
  tested := (Balance.tested (h.spatial cv) k.power (.inl h.pos) cu cf
    (h.regular.source cv h.pos) h.source).trans_eq (h.regular.source_integral cv h.pos)
  drift := h.drift cv

variable {ν : Measure X} [IsFiniteMeasure ν] {μ : ℝ → Measure X}
  {M : ℝ → ℝ} {s T V : ℝ}

/-- Assemble the spatial tests and differentiate the actual p-moment on
the interior. The same chart must represent both the test and the log
density near a given time, but can change with the point and the time. -/
theorem tests_of_charts (k : Config n) (hr : 0 < r)
    (a : Family ν μ v F (Ico s (s+T)))
    (cv : ContinuousOn (Function.uncurry (speed v)) (Ioo s (s+T) ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed F)) (Ioo s (s+T) ×ˢ univ))
    (hV : ∀ j ∈ Ioo s (s+T), (μ j).real univ ≤ V)
    (charts : ∀ j ∈ Ioo s (s+T), ∃ z : Fields k X E j, OnSlice z (μ j) (M j) v F S r) :
    GradientTests k.data μ M v n k.p S r V s T := by
  have mv := moving_of_charts (n := n) (E := E) (R₀ := k.R₀) a
    (by rwa [interior_Ico]) (by rwa [interior_Ico])
    (fun c => c.curve.test k.b k.K) (fun c => c.gradient_diff k.b k.K) (by
      rw [interior_Ico]
      intro j hj x
      obtain ⟨z, h⟩ := charts j hj
      exact ⟨z.q x, h.test x, h.log x⟩)
  have fin (j : ℝ) (hj : j ∈ Ioo s (s+T)) : IsFiniteMeasure (μ j) :=
    finite_exp_density (slice a.logs (Ioo_subset_Ico_self hj))
      (a.density j (Ioo_subset_Ico_self hj))
  refine GradientTests.of_moving mv k.power.le hV ?_ ?_ ?_
  · intro j hj x
    obtain ⟨_, h⟩ := charts j hj
    exact (h.pos x).le
  · intro j hj
    obtain ⟨_, h⟩ := charts j hj
    have := fin j hj
    exact h.compare (slice a.values (Ioo_subset_Ico_self hj))
  · intro j hj
    obtain ⟨_, h⟩ := charts j hj
    have := fin j hj
    exact ⟨h.balance hr (slice a.values (Ioo_subset_Ico_self hj)) (slice cv hj) (slice cf hj)⟩

/-- Lemma 4.9 on the window [s,s+T). The inputs involving S are exactly
the trace and drift absorptions. The estimate depends on r through C₃/r. -/
theorem estimate [∀ j, IsFiniteMeasure (μ j)] (k : Config n) (hr : 0 < r) (hv : 0 ≤ V)
    (hl : 1/(2*(k.p-1)) ≤ k.b.δ/2) (hs : 4*(k.p-1)*S^2 + 2*S ≤ 1/4)
    (hd : 4*S^2*k.b.D ≤ 1)
    (a : Family ν μ v F (Ico s (s+T)))
    (cv : ContinuousOn (Function.uncurry (speed v)) (Ioo s (s+T) ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed F)) (Ioo s (s+T) ×ˢ univ))
    (hV : ∀ j ∈ Ioo s (s+T), (μ j).real univ ≤ V)
    (charts : ∀ j ∈ Ioo s (s+T), ∃ z : Fields k X E j, OnSlice z (μ j) (M j) v F S r) :
    ∀ j ∈ Ioo s (s+T), (j-s)^(1+(n:ℝ)*k.p)*M j ≤ k.data.bound n k.p r V T :=
  (tests_of_charts k hr a cv cf hV charts).estimate (by exact_mod_cast k.dim)
    k.power hr hv hl hs hd

end PCF.ContinuationEstimates.Potential.Gradient
