module

public import Kahler.MomentEvolution
public import PCF.W1pEstimate.Static.SplitDrift
public import PCF.W1pEstimate.Evolution.GradientLocal
import Mathlib.Tactic.Linarith

/-! # Weighted gradient and trace estimates on a time window

Cheng–Tian, Lemmas 4.9 and 4.11.

Both computations feed the same time inequality. All balances are divided
by p. U = ∫uᵖ, W = ∫uᵖ⁺¹ᐟⁿ. Spatial pairing estimates need no flow.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential
open Kahler Kahler.TimeWeight Static.Potential MeasureTheory Set

/-- (4.38)–(4.42). H contains the action of ∂t − Δ_φ on u and R the
zeroth-order change of volume. -/
structure Balance (p G Y d : ℝ) where
  J : ℝ
  H : ℝ
  R : ℝ
  flux : J^2 ≤ G*Y
  equation : d/p = -(p-1)*G + H - J + R

variable {n p S r A c C V U W d : ℝ} {g : GradientData}

/-- (4.45)–(4.57). M is the trace term, X and Y the moving gradient
energies of φ and F. X' is the energy of H+F and U' is ∫uᵖ⁻¹ᐟ².
A includes the lower-order cost of replacing |∇φ|² by u. -/
structure GradientBalance (g : GradientData) (n p S r U W U' d : ℝ) where
  G : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  M : ℝ
  X' : ℝ
  balance : Balance p G Y d
  spatial : GradientTest n p S (g.C₃/r) G M X' U' U Z
  nonneg : 0 ≤ Y
  phiEnergy : 0 ≤ X
  tested : balance.H + balance.R ≤ Z - M/2 + g.A*U - X - g.δ*Y - g.c*W
  drift : X' ≤ g.D * (X + g.δ/2*Y)

theorem GradientBalance.reduce {U' : ℝ} (h : GradientBalance g n p S r U W U' d)
    (hp : 1 < p) (hl : 1/(2*(p-1)) ≤ g.δ/2)
    (hs : 4*(p-1)*S^2 + 2*S ≤ 1/4) (hd : 4*S^2*g.D ≤ 1) :
    d/p ≤ g.C₃/r*U' + (g.A+n*S)*U - g.c*W := by
  have hv := moving_volume hp h.spatial.energy h.nonneg h.balance.flux h.balance.equation
  have h₀ := add_nonneg h.phiEnergy (mul_nonneg (half_pos g.positive).le h.nonneg)
  have hdrift := mul_le_mul_of_nonneg_left h.drift (by positivity : 0 ≤ 4*S^2)
  linarith only [hv, h.tested, h.spatial.bound hp, hdrift, mul_le_mul_of_nonneg_right hd h₀,
    mul_le_mul_of_nonneg_right hs h.spatial.trace, mul_le_mul_of_nonneg_right hl h.nonneg,
    mul_nonneg (sub_nonneg.mpr hp.le) h.spatial.energy]

/-- Specialize the lower-order constant to the one in
SplitTest.of_continuous, after fixing the smoothing radius. -/
def TraceData.coefficients (z : TraceData) (p S r phiBound B M A₀ : ℝ) (hm : 0 < M) :
    Coefficients where
  M := M
  K := splitCost (z.lam p S r) phiBound B
  A₀ := A₀
  conversion := hm
  drift := splitCost_nonneg _ _ _

/-- The signed spatial tests are performed at a single time. N is the
moment of the unweighted squared background gradient of φ. -/
structure LaplacianBalance (z : TraceData) (k : Coefficients) (p S r C U W N d : ℝ) where
  G : ℝ
  Y : ℝ
  T : ℝ
  Q : ℝ
  Z : ℝ
  balance : Balance p G Y d
  spatial : SplitTest p z.Fcoef k.K G Y Q Z U N
  pressure : PressureTest p S (z.C₇/r) z.C₈ G T U Q
  tested : balance.H + balance.R ≤ Z + k.A₀*U - (z.lam p S r/2-z.ric)*T - 2*Y + C
  trace : W ≤ k.M*(T+U)

variable {z : TraceData} {k : Coefficients} {N : ℝ}

theorem LaplacianBalance.reduce (h : LaplacianBalance z k p S r C U W N d)
    (hp : 2 ≤ p) (hsmall : 8*z.C₆ p*p^2/(p-1)*S^2 ≤ 1/2) :
    d/p ≤ k.A (z.loss p S r)*U - k.c*W + C + k.K*N := by
  have hp₁ : 1 < p := by linarith
  have hv := moving_volume hp₁ h.spatial.energy h.spatial.densityEnergy
    h.balance.flux h.balance.equation
  have he : 1/(2*(p-1)) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*(p-1))).mpr (by linarith)
  have hq := h.pressure.bound hp₁ (z.C₆_pos hp₁) hsmall
  have ht := mul_le_mul_of_nonneg_left h.trace k.damping.le
  rw [← mul_assoc, k.unit, one_mul] at ht
  have hr := mul_le_mul_of_nonneg_right (z.reserve p S r) h.pressure.trace
  have hl := mul_le_mul_of_nonneg_right (show k.A₀ + k.K + 1 + z.loss p S r ≤
    k.A (z.loss p S r) from le_max_right _ _) h.pressure.moment
  unfold TraceData.loss at hr hl ⊢
  unfold TraceData.C₆ at hr hl hq ⊢
  linarith only [hv, h.spatial.bound hp₁ zero_lt_one, hq, h.tested, hr, hl, ht,
    mul_le_mul_of_nonneg_right he h.spatial.densityEnergy]

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {μ : ℝ → Measure X} [∀ t, IsFiniteMeasure (μ t)] {u : ℝ → X → ℝ} {s T : ℝ}

/-- Common time argument for both balances. -/
def bound (n p A c C V T : ℝ) : ℝ := max (growthCost n p (p*A) (p*c) (p*C) V T) 0 * T

structure Window (μ : ℝ → Measure X) (u : ℝ → X → ℝ) (s T p V : ℝ) : Prop where
  volume : ∀ t ∈ Ioo s (s+T), (μ t).real univ ≤ V
  spatial : ∀ t ∈ Ioo s (s+T), Continuous (u t)
  nonneg : ∀ t ∈ Ioo s (s+T), ∀ x, 0 ≤ u t x
  time : ContinuousOn (fun t => moment (μ t) p (u t)) (Ico s (s+T))

theorem Window.weighted (h : Window μ u s T p V) (hn : 0 < n) (hp : 0 < p)
    (ha : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioo s (s+T), ∃ d, HasDerivAt (fun r => moment (μ r) p (u r)) d t ∧
      d/p ≤ A * moment (μ t) p (u t) - c * moment (μ t) (p+n⁻¹) (u t) + C) :
    ∀ t ∈ Ioo s (s+T), (t-s)^(1+n*p)*moment (μ t) p (u t) ≤ bound n p A c C V T := by
  refine growth hn hp (mul_nonneg hp.le ha) (mul_pos hp hc) (mul_nonneg hp.le hC)
    h.volume h.spatial h.nonneg h.time ?_
  intro t ht
  obtain ⟨d, hder, hle⟩ := hd t ht
  exact ⟨d, hder, by linarith only [(div_le_iff₀ hp).mp hle]⟩

/-- (4.58)–(4.65). Bound the p−1/2 term by the linear moment and volume. -/
theorem Window.gradient (h : Window μ u s T p V) (hn : 0 < n) (hp : 1 < p)
    (hr : 0 < r) (hv : 0 ≤ V) (hl : 1/(2*(p-1)) ≤ g.δ/2)
    (hs : 4*(p-1)*S^2 + 2*S ≤ 1/4) (hD : 4*S^2*g.D ≤ 1)
    (hd : ∀ t ∈ Ioo s (s+T), ∃ d, HasDerivAt (fun j => moment (μ j) p (u j)) d t ∧
      Nonempty (GradientBalance g n p S r (moment (μ t) p (u t))
        (moment (μ t) (p+n⁻¹) (u t)) (moment (μ t) (p-1/2) (u t)) d)) :
    ∀ t ∈ Ioo s (s+T), (t-s)^(1+n*p)*moment (μ t) p (u t) ≤
      bound n p (g.A+n/8+g.C₃/r) g.c (g.C₃/r*V) V T := by
  have hL := div_nonneg g.smoothing hr.le
  have hS : S ≤ 1/8 := by
    linarith only [hs, mul_nonneg (show 0 ≤ 4*(p-1) by linarith) (sq_nonneg S)]
  refine h.weighted hn (by linarith)
    (add_nonneg (add_nonneg g.linear (by positivity)) hL) g.damping (mul_nonneg hL hv) ?_
  intro t ht
  obtain ⟨d, hder, ⟨b⟩⟩ := hd t ht
  have hm := moment_lower (μ := μ t) (by linarith : 0 ≤ p-1/2)
    (by linarith : p-1/2 ≤ p) (h.spatial t ht) (h.nonneg t ht)
  have extra := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hn.le)
    (moment_nonneg (μ t) p (h.nonneg t ht))
  exact ⟨d, hder, by linarith only [b.reduce hp hl hs hD, extra, mul_le_mul_of_nonneg_left hm hL,
    mul_le_mul_of_nonneg_left (h.volume t ht) hL]⟩

def GradientData.bound (g : GradientData) (n p r V T : ℝ) :=
  g.factor * Potential.bound n p (g.A+n/8+g.C₃/r) g.c (g.C₃/r*V) V T

/-- v is the weighted gradient test function of Lemma 4.9.
N is the p-moment of the unweighted squared gradient. -/
structure GradientTests (g : GradientData) (μ : ℝ → Measure X) (N : ℝ → ℝ)
    (v : ℝ → X → ℝ) (n p S r V s T : ℝ) : Prop where
  window : Window μ v s T p V
  compare : ∀ t ∈ Ioo s (s+T), N t ≤ g.factor * moment (μ t) p (v t)
  test : ∀ t ∈ Ioo s (s+T), ∃ d, HasDerivAt (fun j => moment (μ j) p (v j)) d t ∧
    Nonempty (GradientBalance g n p S r (moment (μ t) p (v t))
      (moment (μ t) (p+n⁻¹) (v t)) (moment (μ t) (p-1/2) (v t)) d)

theorem GradientTests.estimate {f : ℝ → ℝ}
    (h : GradientTests g μ f u n p S r V s T) (hn : 0 < n) (hp : 1 < p)
    (hr : 0 < r) (hv : 0 ≤ V) (hl : 1/(2*(p-1)) ≤ g.δ/2)
    (hs : 4*(p-1)*S^2 + 2*S ≤ 1/4) (hD : 4*S^2*g.D ≤ 1) :
    ∀ t ∈ Ioo s (s+T), (t-s)^(1+n*p)*f t ≤ g.bound n p r V T := by
  have hgrad := h.window.gradient hn hp hr hv hl hs hD h.test
  intro t ht
  apply (mul_le_mul_of_nonneg_left (h.compare t ht)
    (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) (1+n*p))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hgrad t ht) g.unweight

/-- The weighted source p*K*N(t) contributes p*K*D to the slope. -/
def laplacianBound (n p loss C V T D : ℝ) (k : Coefficients) :=
  max (growthCost n p (p*k.A loss) (p*k.c) (p*C) V T + p*k.K*D) 0 * T

theorem Window.laplacian {f : ℝ → ℝ} {D : ℝ} (h : Window μ u s T p V)
    (hn : 0 < n) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hsmall : 8*z.C₆ p*p^2/(p-1)*S^2 ≤ 1/2)
    (hf : ∀ t ∈ Ioo s (s+T), (t-s)^(1+n*p)*f t ≤ D)
    (hd : ∀ t ∈ Ioo s (s+T), ∃ d, HasDerivAt (fun j => moment (μ j) p (u j)) d t ∧
      Nonempty (LaplacianBalance z k p S r C (moment (μ t) p (u t))
        (moment (μ t) (p+n⁻¹) (u t)) (f t) d)) :
    ∀ t ∈ Ioo s (s+T), (t-s)^(1+n*p)*moment (μ t) p (u t) ≤
      laplacianBound n p (z.loss p S r) C V T D k := by
  have hp₀ : 0 < p := by linarith
  refine growth_with_source (E := fun t => p*k.K*f t) hn hp₀
    (mul_nonneg hp₀.le (k.linear _)) (mul_pos hp₀ k.damping) (mul_nonneg hp₀.le hC)
    h.volume h.spatial h.nonneg h.time ?_ ?_
  · intro t ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf t ht) (mul_nonneg hp₀.le k.drift)
  · intro t ht
    obtain ⟨d, hder, ⟨b⟩⟩ := hd t ht
    exact ⟨d, hder, by linarith only [(div_le_iff₀ hp₀).mp (b.reduce hp hsmall)]⟩

end PCF.ContinuationEstimates.Potential
