module

public import PCF.W1pEstimate.Static.TraceTest
public import PCF.W1pEstimate.Static.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weighted inverse trace moments

Cheng–Tian (4.18)–(4.21), including the constant term.
The measure need not be normalized. g denotes the squared moving gradient.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open MeasureTheory PCF.ContinuationEstimates.Pressure
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u v T g : X → ℝ} {p : ℝ}

def mixed (μ : Measure X) (p : ℝ) (u v : X → ℝ) := ∫ x, u x ^ p * v x ∂μ

theorem mixed_young {A ε : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ A) (he : 0 < ε)
    (hu : Continuous u) (hv : Continuous v) (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x) :
    A * mixed μ p u v ≤ ε * moment μ (p+1) u + A * (A/ε)^p * moment μ (p+1) v := by
  have h : Integrable (fun x => u x ^ p * v x) μ :=
    (((Real.continuous_rpow_const hp).comp hu).mul hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i := (integrable_pow (μ := μ) hu (by positivity : 0 ≤ p+1)).const_mul ε
  have j := (integrable_pow (μ := μ) hv (by positivity : 0 ≤ p+1)).const_mul (A*(A/ε)^p)
  have hi := integral_mono (h.const_mul A) (i.add j) fun x =>
    young_linear hp ha he.le (div_nonneg ha he.le) (mul_div_cancel₀ A he.ne').symm.le
      (hun x) (hvn x)
  simp only [Pi.add_apply] at hi
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_const_mul] at hi
  exact hi

/-- (4.19) in the form m u ≤ T. -/
theorem weighted_lower {m : ℝ} (hp : 0 ≤ p) (hu : Continuous u) (ht : Continuous T)
    (hun : ∀ x, 0 ≤ u x) (h : ∀ x, m * u x ≤ T x) :
    m * moment μ (p+1) u ≤ mixed μ p u T := by
  have hf : Integrable (fun x => u x ^ p * T x) μ :=
    (((Real.continuous_rpow_const hp).comp hu).mul ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold moment mixed
  rw [← integral_const_mul]
  refine integral_mono ((integrable_pow hu (by positivity : 0 ≤ p+1)).const_mul m) hf fun x => ?_
  rw [Real.rpow_add_one' (hun x) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (h x) (Real.rpow_nonneg (hun x) p)]

/-- (4.21) with explicit coefficients. In applications u = exp(-λφ-pF) T
and m and D bound exp(λφ+pF) from below and above. -/
theorem estimate {l C n m D : ℝ} (hp : 1 < p) (hl : 0 ≤ l) (hlC : C < l)
    (hn : 1 ≤ n) (hm : 0 < m) (hd : 0 ≤ D)
    (hu : Continuous u) (ht : Continuous T) (hg : Continuous g)
    (hun : ∀ x, 0 ≤ u x) (htn : ∀ x, 0 ≤ T x) (hgn : ∀ x, 0 ≤ g x)
    (lo : ∀ x, m * u x ≤ T x) (hi : ∀ x, T x ≤ D * u x)
    (test : Test p l C n (mixed μ p u T) (moment μ p u) (mixed μ p u g)) :
    let ε := p*(l-C)*m/4
    let A := p*l*n+l*(n-1)
    let B := gradientCost p
    moment μ (p+1) T ≤ D^(p+1) *
      ((A*(A/ε)^p*μ.real Set.univ + B*(B/ε)^p*moment μ (p+1) g)/(2*ε)) := by
  intro ε A B
  have hp' : 0 < p := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have hn₁ := sub_nonneg.mpr hn
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B gradientCost; positivity
  have h₁ := mixed_young (μ := μ) hp'.le ha he hu (continuous_const (y := (1:ℝ)))
    hun (fun _ => zero_le_one)
  simp only [mixed, moment, mul_one, Real.one_rpow, integral_const, smul_eq_mul] at h₁
  have h₂ := mixed_young (μ := μ) hp'.le hb he hu hg hun hgn
  have h₃ := test.bound hp hl (integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (hun x) _) (hgn x))
  have h₄ := mul_le_mul_of_nonneg_left (weighted_lower (μ := μ) hp'.le hu ht hun lo)
    (show 0 ≤ p*(l-C) by positivity)
  have h₅ := moment_mono (μ := μ) (by positivity : 0 ≤ p+1) ht
    (continuous_const.mul hu) htn hi
  unfold moment at h₅
  have eq : (fun x => (D*u x)^(p+1)) = fun x => D^(p+1)*u x^(p+1) :=
    funext fun x => Real.mul_rpow hd (hun x)
  change _ ≤ ∫ x, (D*u x)^(p+1) ∂μ at h₅
  rw [eq, integral_const_mul] at h₅
  refine h₅.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd _))
  apply (le_div_iff₀ (by positivity : 0 < 2*ε)).mpr
  dsimp only [ε, A, B, moment] at *
  linarith only [h₁,h₂,h₃,h₄]

/-- Constants controlling the comparison between the two traces of
the weighted test, independent of any time interval or pressure. -/
structure Parameters (p : ℝ) where
  l : ℝ
  curvature : ℝ
  n : ℝ
  m : ℝ
  M : ℝ
  V : ℝ
  hp : 1 < p
  hl : 0 ≤ l
  hcurv : curvature < l
  hn : 1 ≤ n
  hm : 0 < m
  hM : 0 ≤ M
  hV : 0 < V

namespace Parameters
variable (b : Parameters p)

def ε : ℝ := p * (b.l - b.curvature) * b.m / 4

def linear : ℝ := p * b.l * b.n + b.l*(b.n-1)

def traceCost : ℝ :=
  let B := gradientCost p
  b.M ^ (p+1) * ((b.linear * (b.linear / b.ε) ^ p * b.V + B * (B / b.ε) ^ p) / (2 * b.ε))

theorem ε_pos : 0 < b.ε := by
  have hp := zero_lt_one.trans b.hp
  have hl := b.hcurv
  have hm := b.hm
  unfold ε
  positivity

theorem linear_nonneg : 0 ≤ b.linear :=
  add_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans b.hp.le) b.hl) (zero_le_one.trans b.hn))
    (mul_nonneg b.hl (sub_nonneg.mpr b.hn))

theorem traceCost_nonneg : 0 ≤ b.traceCost := by
  have he := b.ε_pos
  have hl := b.linear_nonneg
  have hM := b.hM
  have hV := b.hV
  have hp := b.hp
  have hp0 := zero_lt_one.trans hp
  unfold traceCost gradientCost
  positivity

theorem trace_combine {v z : ℝ} (hv : v ≤ b.V) (hz : 0 ≤ z) :
    let B := gradientCost p
    b.M ^ (p+1) * ((b.linear * (b.linear / b.ε) ^ p * v + B * (B / b.ε) ^ p * z) /
      (2 * b.ε)) ≤ b.traceCost * (z + 1) := by
  intro B
  have he := b.ε_pos
  have hl := b.linear_nonneg
  have hV := b.hV
  have hp := b.hp
  have hp0 := zero_lt_one.trans hp
  have hb : 0 ≤ B := by unfold B gradientCost; positivity
  have hc : 0 ≤ b.linear * (b.linear / b.ε) ^ p := by positivity
  dsimp only [traceCost]
  rw [mul_assoc (b.M ^ (p+1)), div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg b.hM _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  change _ ≤ (b.linear * (b.linear / b.ε) ^ p * b.V + B * (B / b.ε) ^ p) * (z + 1)
  linarith only [mul_le_mul_of_nonneg_left hv hc,
    mul_nonneg (mul_nonneg hc hV.le) hz, show 0 ≤ B * (B / b.ε) ^ p by positivity]


/-- Lemma 4.1 in the form used both by Corollary 4.2 and the small-F test.
Here g denotes the gradient length, before squaring. -/
theorem from_test (hv : μ.real Set.univ ≤ b.V) (hu : Continuous u) (ht : Continuous T)
    (hg : Continuous g) (hun : ∀ x, 0 ≤ u x) (htn : ∀ x, 0 ≤ T x) (hgn : ∀ x, 0 ≤ g x)
    (lo : ∀ x, b.m * u x ≤ T x) (hi : ∀ x, T x ≤ b.M * u x)
    (test : Test p b.l b.curvature b.n (mixed μ p u T) (moment μ p u)
      (mixed μ p u (fun x => g x ^ 2))) :
    moment μ (p+1) T ≤ b.traceCost * (moment μ (2*(p+1)) g + 1) := by
  have h := estimate b.hp b.hl b.hcurv b.hn b.hm b.hM hu ht (hg.pow 2)
    hun htn (fun _ => sq_nonneg _) lo hi test
  dsimp only at h
  change _ ≤ _ * ((_ + _ * moment μ (p+1) (fun x => g x ^ 2)) / _) at h
  rw [Kahler.moment_sq hgn] at h
  exact h.trans (b.trace_combine hv (moment_nonneg _ _ hgn))

end Parameters

/-- Integrate a pointwise gain of order r. For (4.104) take r = 1/n
and apply trace_gain with v the inverse trace. -/
theorem moment_gain {r M : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hu : Continuous u) (hv : Continuous v) (hu₀ : ∀ x, 0 ≤ u x)
    (gain : ∀ x, u x ^ r ≤ M * (v x + 1)) :
    moment μ (p+r) u ≤ M * (mixed μ p u v + moment μ p u) := by
  have i := integrable_pow (μ := μ) hu hp.le
  have j : Integrable (fun x => u x ^ p * v x) μ :=
    (((Real.continuous_rpow_const hp.le).comp hu).mul hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold mixed moment
  rw [← integral_add j i, ← integral_const_mul]
  refine integral_mono (integrable_pow hu (by positivity)) ((j.add i).const_mul _) fun x => ?_
  dsimp only
  rw [Real.rpow_add' (hu₀ x) (by positivity : p+r ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left (gain x) (Real.rpow_nonneg (hu₀ x) p)]

end PCF.ContinuationEstimates.Static.Trace
