module

public import PCF.W1pEstimate.Evolution.TimeIntegral
public import PCF.W1pEstimate.Static.LaplacianParts
public import PCF.W1pEstimate.Static.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward-trace balance in Cheng–Tian, Lemma 4.11

The fixed normal frame at each point serves both the time derivative and
the four spatial fluxes. We test with exponent m after dividing the time
derivative by m. The background scalar curvature pays for a moment of
order m−1 and thus contributes to both the linear and constant terms.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential.Forward
open Kahler Kahler.TimeIntegral MeasureTheory Set Static.Potential
open scoped Topology RealInnerProductSpace

/-- An upper bound on exp H, chosen after the smoothing radius fixes λ. -/
def weightBound (l : ℝ) (b : GradientWeight) :=
  Real.exp (splitHeight l b.A b.B)

/-- Bound on exp H times the background scalar curvature. -/
def scalarCost (l : ℝ) (b : GradientWeight) (n : ℕ) :=
  n * b.ric * weightBound l b

/-- Coefficient of the inverse trace in (4.104), including the weight. -/
def gainCost (l : ℝ) (b : GradientWeight) (n : ℕ) :=
  (weightBound l b * n * Real.exp b.B) ^ (n : ℝ)⁻¹

theorem scalarCost_nonneg (l : ℝ) (b : GradientWeight) (n : ℕ) :
    0 ≤ scalarCost l b n :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) b.ricci) (Real.exp_pos _).le

/-- C is the additive cost in the divided balance. V is an upper bound
on the total moving volume. No factor of V is hidden in k.A₀. -/
structure CoefficientBounds (b : GradientWeight) (z : TraceData) (k : Coefficients)
    (n : ℕ) (R₀ P₀ m S r V C : ℝ) : Prop where
  dimension : 0 < n
  order : 2 ≤ m
  ricci : z.ric = b.ric
  density : z.Fcoef = 1+2*b.B
  poisson : max |R₀| b.ric ≤ z.C₈
  reserve : 2*b.A+2*b.B*b.ric+b.R ≤ z.lam m S r/2
  split : k.K = splitCost (z.lam m S r) b.A b.B
  gain : gainCost (z.lam m S r) b n ≤ k.M
  linear : sourceCost (z.lam m S r) b P₀ R₀ n + |R₀| +
    scalarCost (z.lam m S r) b n ≤ k.A₀
  constant : scalarCost (z.lam m S r) b n * V ≤ C

variable {b : GradientWeight} {z : TraceData} {k : Coefficients} {n : ℕ}
  {R₀ P₀ m S r V C t l : ℝ}

theorem CoefficientBounds.lam_nonneg (h : CoefficientBounds b z k n R₀ P₀ m S r V C) :
    0 ≤ z.lam m S r := by
  linarith only [h.reserve, b.potential, mul_nonneg b.density b.ricci, b.curvature]

theorem weight_le {φ F : ℝ} (hl : 0 ≤ l) (ha : |φ| ≤ b.A) (hf : |F| ≤ b.B) :
    Real.exp (H l φ F) ≤ weightBound l b := by
  have hv : φ^2 ≤ b.A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hw : F^2 ≤ b.B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hf 2
  apply Real.exp_le_exp.mpr
  unfold H splitHeight
  linarith only [hv, hw, mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hl]

section Integral
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {u W Δ R y : X → ℝ} {D A L B : ℝ}

/-- Separate the signed background Laplacian, the scalar-curvature
allowance D and the two dissipative terms. The estimate
∫ u^(m−1) ≤ volume + ∫ u^m is applied only to the scalar term. -/
theorem integral_source (hm : 1 ≤ m) (hu : ∀ x, 0 < u x)
    (cu : Continuous u) (cw : Continuous W) (cp : Continuous Δ)
    (cr : Continuous R) (cy : Continuous y)
    (hd : 0 ≤ D) (hv : μ.real univ ≤ V) (ha : A+D ≤ B) (hc : D*V ≤ C) :
    (∫ x, u x ^ (m-1) * (W x * Δ x + D + u x * (A - L*R x - 2*y x)) ∂μ) ≤
      (∫ x, u x ^ (m-1) * W x * Δ x ∂μ) + B*moment μ m u -
        L*(∫ x, u x ^ m * R x ∂μ) - 2*(∫ x, u x ^ m * y x ∂μ) + C := by
  have h₀ := sub_nonneg.mpr hm
  have h₁ := zero_le_one.trans hm
  have cu₀ := cu.rpow_const (p := m-1) fun _ => .inr h₀
  have cu₁ := cu.rpow_const (p := m) fun _ => .inr h₁
  have hi {f : X → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iz := hi ((cu₀.mul cw).mul cp)
  have id := (hi cu₀).const_mul D
  have ia := (hi cu₁).const_mul A
  have ir := (hi (cu₁.mul cr)).const_mul L
  have iy := (hi (cu₁.mul cy)).const_mul 2
  have he (x : X) : u x ^ (m-1) * (W x * Δ x + D + u x * (A - L*R x - 2*y x)) =
      u x ^ (m-1) * W x * Δ x + D*u x ^ (m-1) + A*u x ^ m -
        L*(u x ^ m * R x) - 2*(u x ^ m * y x) := by
    have e : u x ^ m = u x ^ (m-1) * u x := by
      rw [← Real.rpow_add_one (hu x).ne', sub_add_cancel]
    rw [e]
    ring
  simp_rw [he]
  erw [integral_sub (((iz.add id).add ia).sub ir) iy, integral_sub ((iz.add id).add ia) ir,
    integral_add (iz.add id) ia, integral_add iz id, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp only [Pi.mul_apply]
  have hn (x : X) := (hu x).le
  have h := mul_le_mul_of_nonneg_left
    (moment_lower (μ := μ) h₀ (by linarith : m-1 ≤ m) cu hn) hd
  have h' := mul_le_mul_of_nonneg_right ha (moment_nonneg μ m hn)
  unfold moment at h h' ⊢
  linarith only [h, h', hc, mul_le_mul_of_nonneg_left hv hd]

end Integral
variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The background gradient length in the unweighted moment from Lemma 4.9. -/
def phiGrad (q : X → TimeChart n E t R₀) (x : X) :=
  Real.sqrt (((q x).s.normSq (q x).s.phi (q x).s.x).re)

namespace Fields
variable (q : X → TimeChart n E t R₀) (l : ℝ) (a : X → E → ℂ) (x : X)

def φ := ((q x).s.phi (q x).s.x).re
def F := ((q x).s.F (q x).s.x).re
def W := Real.exp (H l (φ q x) (F q x))
def T := Wedge.trace (q x).s.a
def R := Wedge.trace (q x).s.w
def U := (q x).s.forwardTest (exponent (q x).s l)
def Δu := (q x).s.lap (U q l x)
def ΔF := (q x).s.lap (q x).s.F
def d := (q x).s.movingPairing (U q l x) (U q l x)
def y := (q x).s.movingPairing (q x).s.F (q x).s.F
def J := (q x).s.movingPairing (U q l x) (q x).s.F
def Q := (q x).s.movingPairing (q x).P (q x).P
def Δ₀P := (q x).s.normalLap (q x).P
def ΔP := (q x).s.lap (q x).P
def zu := (q x).s.normalPairing (U q l x) (q x).P
def zφ := (q x).s.normalPairing (q x).s.phi (q x).P
def zF := (q x).s.normalPairing (q x).s.F (q x).P
def j := (q x).s.movingPairing (U q l x) (q x).P
def e := ((q x).P (q x).s.x).re - (a x (q x).s.x).re
def v := (q x).s.movingPairing (q x).P (a x)

theorem T_pos (hn : 0 < n) : 0 < T q x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ => (q x).s.pos i) Finset.univ_nonempty

theorem R_nonneg : 0 ≤ R q x :=
  Finset.sum_nonneg (s := Finset.univ) (fun i _ => (q x).s.w_nonneg i)

theorem phiGrad_sq : phiGrad q x ^ 2 = ((q x).s.normSq (q x).s.phi (q x).s.x).re :=
  Real.sq_sqrt ((q x).s.normSq_nonneg _)

theorem gram {L : ℝ} (ha : ((q x).s.normSq (a x) (q x).s.x).re ≤ L^2) :
    zu q l x ^ 2 ≤ T q x ^ 2 * (d q l x * Q q x) ∧
    zφ q x ^ 2 ≤ phiGrad q x ^ 2 * (T q x * Q q x) ∧
    zF q x ^ 2 ≤ T q x ^ 2 * (y q x * Q q x) ∧
    v q a x ^ 2 ≤ Q q x * (L^2 * R q x) ∧
    j q l x ^ 2 ≤ d q l x * Q q x := by
  let s := (q x).s
  let grad (f : E → ℂ) := ScalarHessian.grad s.X s.Y f s.x
  have h (f g : E → ℂ) : s.normalPairing f g = Wedge.metric 1 (grad f) (grad g) := by
    simp only [NormalPair.normalPairing, Wedge.metric, Pi.one_apply, one_mul]
    rfl
  refine laplacian_grams (fun i => inv_pos.mpr (s.pos i)) (grad (U q l x))
    (grad s.phi) (grad s.F) (grad (q x).P) (grad (a x)) ?_ rfl rfl rfl rfl ?_ ?_
    (h _ _) (h _ _) (h _ _) rfl rfl
  · simp [T, Wedge.trace, s]
  · rw [← h, s.normalPairing_self, phiGrad_sq]
  · rw [← h, s.normalPairing_self]
    exact ha

end Fields

open Fields
variable [MeasurableSpace X] [MetricSpace X]

/-- Continuity of the scalar contractions. No regularity of the
eigenvectors as a function of the center is required. -/
structure Regular (q : X → TimeChart n E t R₀) (l : ℝ) (a : X → E → ℂ) : Prop where
  phi : Continuous (φ q)
  density : Continuous (F q)
  trace : Continuous (T q)
  inverse : Continuous (R q)
  gradPhi : Continuous (phiGrad q)
  lap : Continuous (Δu q l)
  lapLog : Continuous (ΔF q)
  grad : Continuous (d q l)
  gradLog : Continuous (y q)
  pair : Continuous (J q l)
  pressure : Continuous (Q q)
  baseLap : Continuous (Δ₀P q)
  testP : Continuous (zu q l)
  phiP : Continuous (zφ q)
  densityP : Continuous (zF q)
  error : Continuous (e q a)
  smoothP : Continuous (v q a)
  movingP : Continuous (j q l)

/-- Four applications of the spatial divergence law. The moving measure
changes the coefficient in front of zF to 1+2F in the third flux. -/
structure Fluxes (μ : Measure X) (u : X → ℝ) (q : X → TimeChart n E t R₀)
    (l : ℝ) (a : X → E → ℂ) : Prop where
  energy : Green μ u (Δu q l) (d q l)
  log : Green μ u (ΔF q) (J q l)
  split : Green μ u
    (fun x => W q l x * (Δ₀P q x + (2*φ q x-l)*zφ q x + (1+2*F q x)*zF q x))
    (fun x => W q l x * zu q l x)
  error : Green μ u (fun x => Q q x - v q a x + e q a x * ΔP q x)
    (fun x => e q a x * j q l x)

/-- The representative a is a smoothed approximation to P. Only its
value and its first derivative occur in (4.87)–(4.104). -/
structure OnSlice (μ : Measure X) (u f : ℝ → X → ℝ) (q : X → TimeChart n E t R₀)
    (a : X → E → ℂ) (b : GradientWeight) (z : TraceData) (P₀ m S r V : ℝ) : Prop where
  volume : μ.real univ ≤ V
  test : ∀ x, (fun i => u i x) =ᶠ[𝓝 t] Forward.test (q x).s (z.lam m S r) (q x).u
  logs : ∀ x, (fun i => f i x) =ᶠ[𝓝 t] (q x).log
  potential : ∀ x, |φ q x| ≤ b.A
  density : ∀ x, |F q x| ≤ b.B
  pressure : ∀ x, |((q x).P (q x).s.x).re| ≤ P₀
  ricci : ∀ x i, |((q x).s.ricci (q x).s.g₀ i i).re| ≤ b.ric
  curvature : ∀ x, (q x).s.curvatureLower b.R
  error : ∀ x, |e q a x| ≤ S
  smooth : ∀ x, ((q x).s.normSq (a x) (q x).s.x).re ≤ (z.C₇/r)^2
  regular : Regular q (z.lam m S r) a
  flux : Fluxes μ (u t) q (z.lam m S r) a

namespace OnSlice
variable {μ : Measure X} {u f : ℝ → X → ℝ} {q : X → TimeChart n E t R₀}
  {a : X → E → ℂ} (h : OnSlice μ u f q a b z P₀ m S r V)
include h

theorem value (x : X) : u t x = W q (z.lam m S r) x * T q x := by
  have hv : u t x = Forward.test (q x).s (z.lam m S r) (q x).u t :=
    (h.test x).self_of_nhds
  rw [hv, Forward.test, weight_at _ _ (q x).at_u, (q x).s.forwardAt_eq (q x).at_u]
  rfl

theorem positive (hn : 0 < n) (x : X) : 0 < u t x := by
  rw [h.value]
  exact mul_pos (Real.exp_pos _) (T_pos q x hn)

theorem weight : Continuous (W q (z.lam m S r)) :=
  (((continuous_const.mul h.regular.phi).add (h.regular.phi.pow 2)).add
    (h.regular.density.pow 2)).rexp

theorem spatial : Spatial μ (u t) (Δu q (z.lam m S r)) (ΔF q) (d q (z.lam m S r))
    (y q) (J q (z.lam m S r)) where
  values := by rw [funext h.value]; exact h.weight.mul h.regular.trace
  nonneg x := by rw [h.value]; exact mul_nonneg (Real.exp_pos _).le (q x).s.referenceTrace_nonneg
  lap := h.regular.lap
  lapLog := h.regular.lapLog
  grad := h.regular.grad
  gradLog := h.regular.gradLog
  pair := h.regular.pair
  energy x := (q x).s.movingPairing_nonneg _
  energyLog x := (q x).s.movingPairing_nonneg _
  gram x := (q x).s.movingPairing_gram _ _
  green := h.flux.energy
  logGreen := h.flux.log

theorem continuous_lapP (cf : Continuous (speed f t)) : Continuous (ΔP q) := by
  have he : ΔP q = fun x => speed f t x - ΔF q x := funext fun x =>
    (q x).poisson.trans ((q x).log_source (h.logs x)).symm
  rw [he]
  exact cf.sub h.regular.lapLog

theorem lapP_bound (hk : CoefficientBounds b z k n R₀ P₀ m S r V C) (x : X) :
    |ΔP q x| ≤ z.C₈ * (R q x + 1) := by
  rw [ΔP, (q x).poisson]
  exact (pressure_lap_cost (R_nonneg q x) ((q x).s.traceRicci_bound (h.ricci x))).trans
    (mul_le_mul_of_nonneg_right hk.poisson (add_nonneg (R_nonneg q x) zero_le_one))

/-- Pointwise form of (4.104). Both the log density and the forward
trace come from the same diagonal matrix as the inverse trace. -/
theorem gain (hk : CoefficientBounds b z k n R₀ P₀ m S r V C) (x : X) :
    u t x ^ (n : ℝ)⁻¹ ≤ k.M * (R q x + 1) := by
  have hw := weight_le hk.lam_nonneg (h.potential x) (h.density x)
  have det := (q x).s.density_prod.symm.trans (q x).s.density_exp
  have hv : u t x ≤ weightBound (z.lam m S r) b * T q x := by
    rw [h.value]
    exact mul_le_mul_of_nonneg_right hw (T_pos q x hk.dimension).le
  exact (Static.trace_gain hk.dimension (q x).s.pos det ((le_abs_self _).trans (h.density x))
    (Real.exp_pos _).le (h.spatial.nonneg x) hv).trans
    (mul_le_mul_of_nonneg_right hk.gain (add_nonneg (R_nonneg q x) zero_le_one))

/-- The volume derivative already appears here with coefficient 1/m.
Only the nonpositive potential energy is discarded. -/
theorem source (hk : CoefficientBounds b z k n R₀ P₀ m S r V C) (x : X) :
    let l := z.lam m S r
    speed u t x - Δu q l x + ((speed f t x - ΔF q x)/m)*u t x ≤
      W q l x * Δ₀P q x + scalarCost l b n +
        u t x * (sourceCost l b P₀ R₀ n + |R₀| - (l/2-z.ric)*R q x - 2*y q x) := by
  let s := (q x).s
  intro l
  have hr : s.scalarBase ≤ n * b.ric := by
    simpa only [Fintype.card_fin] using (abs_le.mp (s.scalarBase_bound (h.ricci x))).2
  have hs : W q l x * s.scalarBase ≤ scalarCost l b n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (weight_le hk.lam_nonneg (h.potential x) (h.density x))
        (mul_nonneg (Nat.cast_nonneg _) b.ricci))
  have hm : 1 ≤ m := by linarith only [hk.order]
  refine ((q x).trace_source b l (h.test x) (h.logs x) (h.potential x) (h.density x)
    (h.pressure x) hm (h.ricci x) (h.curvature x) hk.reserve).trans ?_
  rw [h.value, hk.ricci]
  change W q l x * (Δ₀P q x + s.scalarBase + T q x *
    (sourceCost l b P₀ R₀ n + |R₀| - (l/2-b.ric)*R q x -
      2*s.movingPairing s.phi s.phi - 2*y q x)) ≤
    W q l x * Δ₀P q x + scalarCost l b n + W q l x * T q x *
    (sourceCost l b P₀ R₀ n + |R₀| - (l/2-b.ric)*R q x - 2*y q x)
  have hx : 0 ≤ W q l x * T q x := (mul_pos (Real.exp_pos _) (T_pos q x hk.dimension)).le
  linarith only [hs, mul_nonneg hx (s.movingPairing_nonneg s.phi)]

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- Assemble the two pressure tests and the tested parabolic identity
at one time. Here N is the 2m moment of the background gradient length. -/
def balance (hk : CoefficientBounds b z k n R₀ P₀ m S r V C)
    (cu : Continuous (speed u t)) (cf : Continuous (speed f t)) :
    LaplacianBalance z k m S r C (moment μ m (u t)) (moment μ (m+(n:ℝ)⁻¹) (u t))
      (moment μ (2*m) (phiGrad q)) (TimeIntegral.rate μ m (u t) (speed u t) (speed f t)) := by
  let l := z.lam m S r
  have hm : 1 < m := by linarith only [hk.order]
  have hp := zero_lt_one.trans hm
  have ht := h.positive hk.dimension
  have g := h.spatial
  have c := h.regular
  have hg (x : X) := gram q l a x (h.smooth x)
  have hq (x : X) : 0 ≤ Q q x := (q x).s.movingPairing_nonneg _
  refine {
    G := ∫ x, u t x ^ (m-2) * d q l x ∂μ
    Y := ∫ x, u t x ^ m * y q x ∂μ
    T := ∫ x, u t x ^ m * R q x ∂μ
    Q := ∫ x, u t x ^ m * Q q x ∂μ
    Z := ∫ x, u t x ^ (m-1) * W q l x * Δ₀P q x ∂μ
    balance := Balance.of_green g hm (.inl ht) cu cf
    spatial := ?_
    pressure := ?_
    tested := ?_
    trace := Static.Trace.moment_gain hp (inv_pos.mpr (by exact_mod_cast hk.dimension))
      g.values c.inverse g.nonneg (h.gain hk) }
  · rw [hk.density, hk.split]
    exact SplitTest.of_green hk.order hk.lam_nonneg h.potential h.density
      c.trace c.gradPhi c.grad c.gradLog c.pressure c.phi c.density c.testP c.phiP c.densityP
      c.baseLap (fun x => T_pos q x hk.dimension) (fun _ => Real.sqrt_nonneg _) g.energy
      g.energyLog hq (fun _ => rfl) h.value (fun x => (hg x).1) (fun x => (hg x).2.1)
      (fun x => (hg x).2.2.1) h.flux.split
  · exact PressureTest.of_green g.values c.grad c.pressure c.inverse c.error c.smoothP
      (h.continuous_lapP cf) c.movingP ht g.energy hq (R_nonneg q) h.error
      (fun x => (hg x).2.2.2.1) (h.lapP_bound hk) (fun x => (hg x).2.2.2.2) h.flux.error m
  · refine (Balance.tested g hm (.inl ht) cu cf ?_ (h.source hk)).trans
      (integral_source hm.le ht g.values h.weight c.baseLap c.inverse c.gradLog
        (scalarCost_nonneg _ _ _) h.volume hk.linear hk.constant)
    exact ((h.weight.mul c.baseLap).add continuous_const).add
      (g.values.mul ((continuous_const.sub (continuous_const.mul c.inverse)).sub
        (continuous_const.mul c.gradLog)))

end OnSlice

omit [MetricSpace X] in
/-- Convert the 2m moment in the split test to the m moment of the
squared gradient used by the preceding gradient balance. -/
theorem phiGrad_moment (μ : Measure X) (q : X → TimeChart n E t R₀) (m : ℝ) :
    moment μ (2*m) (phiGrad q) =
      moment μ m (fun x => ((q x).s.normSq (q x).s.phi (q x).s.x).re) := by
  rw [← moment_sq (g := phiGrad q) (fun _ => Real.sqrt_nonneg _)]
  simp_rw [phiGrad_sq]

variable [CompactSpace X] [BorelSpace X]

/-- A derivative of the integral is obtained from the moving density
and the two continuous velocities. N may be shared with Lemma 4.9. -/
theorem OnSlice.tested {ν : Measure X} [IsFiniteMeasure ν] {μ : ℝ → Measure X}
    {u f : ℝ → X → ℝ} {q : X → TimeChart n E t R₀} {a : X → E → ℂ}
    {I : Set ℝ} {N : ℝ} (h : OnSlice (μ t) u f q a b z P₀ m S r V)
    (hk : CoefficientBounds b z k n R₀ P₀ m S r V C)
    (time : Moving ν μ u f I) (ht : t ∈ interior I)
    (hn : N = moment (μ t) m (fun x => ((q x).s.normSq (q x).s.phi (q x).s.x).re)) :
    ∃ d, HasDerivAt (fun i => moment (μ i) m (u i)) d t ∧
      Nonempty (LaplacianBalance z k m S r C (moment (μ t) m (u t))
        (moment (μ t) (m+(n:ℝ)⁻¹) (u t)) N d) := by
  have : IsFiniteMeasure (μ t) :=
    finite_exp_density (slice time.logs (interior_subset ht)) (time.density t (interior_subset ht))
  rw [hn, ← phiGrad_moment]
  exact ⟨_, time.moment_deriv (by linarith only [hk.order]) ht,
    ⟨h.balance hk (slice time.velocity ht) (slice time.variation ht)⟩⟩

end PCF.ContinuationEstimates.Potential.Forward
