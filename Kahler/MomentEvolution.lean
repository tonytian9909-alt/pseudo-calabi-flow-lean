module

public import Kahler.Moment
public import Kahler.TimeWeight
public import Kahler.QuadraticAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time decay from a superlinear moment inequality

The power increment, drift and volume are parameters. The pointwise
Young estimate avoids normalizing a time-dependent measure.
-/
@[expose] public section
noncomputable section
namespace Kahler.TimeWeight
open MeasureTheory Set

theorem young_time {p γ b c t u : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hc : 0 < c) (ht : 0 < t) (hu : 0 ≤ u) :
    b * t ^ (γ-1) * u ^ p - t ^ γ * c * u ^ (p+1) ≤
      t ^ (γ-1-p) * (b * (b/c) ^ p) := by
  have h := young_linear hp hb hc.le (div_nonneg hb hc.le) (mul_div_cancel₀ b hc.ne').symm.le
    (mul_nonneg ht.le hu) zero_le_one
  rw [mul_one, Real.one_rpow, mul_one, Real.mul_rpow ht.le hu, Real.mul_rpow ht.le hu] at h
  have h₁ : t ^ (γ-1-p) * t ^ p = t ^ (γ-1) := by
    rw [← Real.rpow_add ht, sub_add_cancel]
  have h₂ : t ^ (γ-1-p) * t ^ (p+1) = t ^ γ := by
    rw [← Real.rpow_add ht, show γ-1-p+(p+1) = γ by ring]
  rw [← h₁, ← h₂]
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le (γ-1-p))]

/-- Upper bound for the first two terms of (4.172), including the volume
factor when ω_φⁿ is not normalized to a probability. -/
theorem moment_time {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ}
    {p γ b c t : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 < c) (ht : 0 < t)
    (hu : Continuous u) (h : ∀ x, 0 ≤ u x) :
    b * t ^ (γ-1) * moment μ p u - t ^ γ * c * moment μ (p+1) u ≤
      μ.real univ * (t ^ (γ-1-p) * (b * (b/c) ^ p)) := by
  have i₁ := (integrable_pow (μ := μ) hu hp).const_mul (b * t ^ (γ-1))
  have i₂ := (integrable_pow (μ := μ) hu (by linarith : 0 ≤ p+1)).const_mul (t ^ γ * c)
  have hi := integral_mono (i₁.sub i₂)
    (integrable_const (t ^ (γ-1-p) * (b * (b/c) ^ p)))
    (fun x => young_time hp hb hc ht (h x))
  simp only [Pi.sub_apply] at hi
  rw [integral_sub i₁ i₂, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hi
  exact hi


/-- The cost of differentiating an Lᵖ moment against a changing volume,
after integrating the Laplacian of its log density by parts. All terms
are divided by p. G and Y are the Dirichlet costs for u and log density,
H is the source integral, and R the remaining change of volume. -/
theorem moving_volume {p G Y J H R d : ℝ} (hp : 1 < p) (hg : 0 ≤ G) (hy : 0 ≤ Y)
    (hj : J^2 ≤ G*Y) (balance : d/p = -(p-1)*G + H - J + R) :
    d/p ≤ -(p-1)/2*G + H + 1/(2*(p-1))*Y + R := by
  have h := gram_young (-1) (by linarith : 0 < (p-1)/2) hg hy hj
  rw [show 4*((p-1)/2) = 2*(p-1) by ring] at h
  linarith only [balance, h]

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  {n p A c C V s L : ℝ}

/-- Bound for the derivative of t^(1+np) ∫uᵖ, uniform as t tends to zero. -/
def growthCost (n p A c C V L : ℝ) : ℝ :=
  let b := 1+n*p+A*L
  V * (b*(b/c)^(n*p)) + C * L^(1+n*p)

theorem growth_slope {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ} {t d : ℝ}
    (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : 0 < t) (hl : t ≤ L) (hv : μ.real univ ≤ V) (hu : Continuous u)
    (hu₀ : ∀ x, 0 ≤ u x)
    (hd : d ≤ A * moment μ p u - c * moment μ (p+n⁻¹) u + C) :
    (1+n*p)*t^(1+n*p-1)*moment μ p u + t^(1+n*p)*d ≤ growthCost n p A c C V L := by
  let b := 1+n*p+A*L
  have hl' := ht.trans_le hl
  have hb : 0 ≤ b := by unfold b; positivity
  have hw : 0 ≤ 1+n*p := by positivity
  have hv₀ : Continuous (fun x => u x ^ n⁻¹) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ n⁻¹)).comp hu
  have h := moment_time (μ := μ) (γ := 1+n*p) (by positivity : 0 ≤ n*p) hb hc ht hv₀
    (fun x => Real.rpow_nonneg (hu₀ x) _)
  have hpow (r : ℝ) : moment μ r (fun x => u x ^ n⁻¹) = moment μ (n⁻¹*r) u := by
    unfold moment
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Real.rpow_mul (hu₀ x) _ _).symm)
  rw [hpow, hpow, inv_mul_cancel_left₀ hn.ne', mul_add, inv_mul_cancel_left₀ hn.ne', mul_one,
    show 1+n*p-1-n*p = 0 by ring, Real.rpow_zero, one_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg ht.le (1+n*p))
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hl hw) hC
  have h₃ := mul_le_mul_of_nonneg_right hv (show 0 ≤ b*(b/c)^(n*p) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha)
    (mul_nonneg (Real.rpow_nonneg ht.le (1+n*p-1)) (moment_nonneg μ p hu₀))
  rw [show 1+n*p-1 = n*p by ring] at h h₄ ⊢
  have et : t^(1+n*p) = t^(n*p)*t := by rw [add_comm, Real.rpow_add_one ht.ne']
  rw [et] at h h₁ h₂ ⊢
  dsimp only [growthCost, b] at *
  linarith only [h, h₁, h₂, h₃, h₄]

/-- A source term needs only an upper bound after multiplication by the
time weight. It need not stay bounded near the initial time. -/
theorem growth_slope_with_source {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ}
    {t d E D : ℝ}
    (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : 0 < t) (hl : t ≤ L) (hv : μ.real univ ≤ V) (hu : Continuous u)
    (hu₀ : ∀ x, 0 ≤ u x) (hE : t^(1+n*p) * E ≤ D)
    (hd : d ≤ A * moment μ p u - c * moment μ (p+n⁻¹) u + C + E) :
    (1+n*p)*t^(1+n*p-1)*moment μ p u + t^(1+n*p)*d ≤ growthCost n p A c C V L + D := by
  have h := growth_slope hn hp ha hc hC ht hl hv hu hu₀ (sub_le_iff_le_add.mpr hd)
  linarith only [h, hE]

/-- Growth on a translated time window with an additional signed source.
The constant D is independent of time, with no sign restriction. -/
theorem growth_with_source {μ : ℝ → Measure X} [∀ t, IsFiniteMeasure (μ t)] {u : ℝ → X → ℝ}
    {E : ℝ → ℝ} {D : ℝ}
    (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioo s (s+L), (μ t).real univ ≤ V)
    (hu : ∀ t ∈ Ioo s (s+L), Continuous (u t))
    (hu₀ : ∀ t ∈ Ioo s (s+L), ∀ x, 0 ≤ u t x)
    (hcont : ContinuousOn (fun t => moment (μ t) p (u t)) (Ico s (s+L)))
    (hE : ∀ t ∈ Ioo s (s+L), (t-s)^(1+n*p) * E t ≤ D)
    (hd : ∀ t ∈ Ioo s (s+L), ∃ d, HasDerivAt (fun r => moment (μ r) p (u r)) d t ∧
      d ≤ A * moment (μ t) p (u t) - c * moment (μ t) (p+n⁻¹) (u t) + C + E t) :
    ∀ t ∈ Ioo s (s+L), (t-s)^(1+n*p) * moment (μ t) p (u t) ≤
      max (growthCost n p A c C V L + D) 0 * L := by
  apply integrate (by positivity) hcont
  intro t ht
  obtain ⟨d, hd₁, hs⟩ := hd t ht
  exact ⟨d, hd₁, growth_slope_with_source hn hp ha hc hC (sub_pos.mpr ht.1)
    (by linarith [ht.2]) (hv t ht) (hu t ht) (hu₀ t ht) (hE t ht) hs⟩

/-- A single proof covers the gradient and Laplacian moments, allowing
a different spatial measure at each time. -/
theorem growth {μ : ℝ → Measure X} [∀ t, IsFiniteMeasure (μ t)] {u : ℝ → X → ℝ}
    (hn : 0 < n) (hp : 0 < p) (ha : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioo s (s+L), (μ t).real univ ≤ V)
    (hu : ∀ t ∈ Ioo s (s+L), Continuous (u t))
    (hu₀ : ∀ t ∈ Ioo s (s+L), ∀ x, 0 ≤ u t x)
    (hcont : ContinuousOn (fun t => moment (μ t) p (u t)) (Ico s (s+L)))
    (hd : ∀ t ∈ Ioo s (s+L), ∃ d, HasDerivAt (fun r => moment (μ r) p (u r)) d t ∧
      d ≤ A * moment (μ t) p (u t) - c * moment (μ t) (p+n⁻¹) (u t) + C) :
    ∀ t ∈ Ioo s (s+L), (t-s)^(1+n*p) * moment (μ t) p (u t) ≤
      max (growthCost n p A c C V L) 0 * L := by
  simpa only [add_zero] using growth_with_source (E := fun _ => 0) (D := 0)
    hn hp ha hc hC hv hu hu₀ hcont (by simp) (by simpa only [add_zero] using hd)

end Kahler.TimeWeight
