module

public import PCF.W1pEstimate.Evolution.PressureTrace
public import PCF.W1pEstimate.Evolution.PressureVolume
public import PCF.W1pEstimate.Evolution.PressureTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gradient moments from pressure approximation

Lemma 4.14 and Remark 4.15, pressure approximation branch.

The moment differentiated is always ∫ (exp(δ F²) |∇_φ F|²)ᵖ ω_φⁿ.
The spatial test, Lemma 4.13, and the time-weighted trace estimate from
Lemma 4.11 are separate inputs. The constants are uniform over translated
time windows and need no control of the initial gradient.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
variable {B p δ C A₀ A K E V H γ s L : ℝ}

/-- Uniform upper bound for the derivative in (4.172). H bounds the weighted
trace moment, V the moving volume. -/
def slopeBound (B p δ C K A₀ E V H γ L : ℝ) : ℝ :=
  let c := damping δ B / 4
  let D := cost p C (damping δ B)
  V * (L ^ (γ-1-p) * (γ * (γ/c)^p)) +
    (D + D / K * A₀) * H + D / K * E * L ^ γ

/-- Time-weighted derivative on the slice at elapsed time t. -/
theorem Slice.slope (a : Slice X) {t d : ℝ}
    (h : Good B p δ) (hγ : p+1 ≤ γ) (hC : 0 ≤ C) (ha : 0 ≤ A)
    (hk : threshold p C δ B A ≤ K) (ha₀ : 0 ≤ A₀) (he : 0 ≤ E)
    (ht : 0 < t) (ht' : t ≤ L) (hv : a.μ.real univ ≤ V)
    (hf : ∀ x, |a.F x| ≤ B) (hs : a.Static p K A₀ A E)
    (hr : t ^ γ * moment a.μ (p+1) a.R ≤ H)
    (hd : a.Evolution p δ B C d) :
    γ * t ^ (γ-1) * a.energy p δ + t ^ γ * d ≤ slopeBound B p δ C K A₀ E V H γ L := by
  have hp : 0 ≤ p := zero_le_one.trans h.large.le
  have hγ' : 0 ≤ γ := by linarith
  have hK : 0 ≤ K := (show (0:ℝ) ≤ 2 by norm_num).trans (threshold_two.trans hk)
  have hc : 0 < damping δ B / 4 := div_pos h.damping_pos (by norm_num)
  have hD := cost_nonneg (p := p) hC h.damping_pos
  have htime := moment_time (μ := a.μ) (γ := γ) hp hγ' hc ht a.contU (a.u_nonneg (δ := δ))
  have hv' : 0 ≤ V := (measureReal_nonneg).trans hv
  have hv'' := mul_le_mul hv (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ht.le ht' (by linarith : 0 ≤ γ-1-p))
    (show 0 ≤ γ * (γ / (damping δ B / 4)) ^ p by positivity))
    (by positivity) hv'
  have hder := mul_le_mul_of_nonneg_left (a.absorbed h hf hC ha hk hs hd)
    (Real.rpow_nonneg ht.le γ)
  have htrace := mul_le_mul_of_nonneg_left hr (show 0 ≤ cost p C (damping δ B) +
    cost p C (damping δ B) / K * A₀ by positivity)
  have herr := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le ht' hγ')
    (show 0 ≤ cost p C (damping δ B) / K * E by positivity)
  dsimp only [slopeBound]
  unfold energy at hder ⊢
  linarith only [htime, hv'', hder, htrace, herr]

/-- (4.147). Choose γ = exponent n p in the application. K can be chosen
before the tolerance of Lemma 4.13 and the time window. -/
theorem weighted (a : ℝ → Slice X)
    (h : Good B p δ) (hγ : p+1 ≤ γ) (hC : 0 ≤ C) (ha : 0 ≤ A)
    (hk : threshold p C δ B A ≤ K) (ha₀ : 0 ≤ A₀) (he : 0 ≤ E)
    (hv : ∀ t ∈ Ioo s (s+L), (a t).μ.real univ ≤ V)
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |(a t).F x| ≤ B)
    (hs : ∀ t ∈ Ioo s (s+L), (a t).Static p K A₀ A E)
    (hr : ∀ t ∈ Ioo s (s+L), (t-s) ^ γ * moment (a t).μ (p+1) (a t).R ≤ H)
    (hc : ContinuousOn (fun t => (a t).energy p δ) (Ico s (s+L)))
    (hd : ∀ t ∈ Ioo s (s+L), ∃ d, HasDerivAt (fun r => (a r).energy p δ) d t ∧
      (a t).Evolution p δ B C d) :
    ∀ t ∈ Ioo s (s+L), (t-s) ^ γ * moment (a t).μ p (a t).g ≤
      max (slopeBound B p δ C K A₀ E V H γ L) 0 * L := by
  have hp := zero_le_one.trans h.large.le
  have hh := integrate (J := slopeBound B p δ C K A₀ E V H γ L)
    (by linarith : 0 < γ) hc (by
      intro t ht
      obtain ⟨d, hder, hle⟩ := hd t ht
      exact ⟨d, hder, (a t).slope h hγ hC ha hk ha₀ he (sub_pos.mpr ht.1)
        (by linarith [ht.2]) (hv t ht) (hf t ht) (hs t ht) (hr t ht) hle⟩)
  intro t ht
  exact (mul_le_mul_of_nonneg_left ((a t).gradient_le hp h.positive)
    (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) γ)).trans (hh t ht)

export Kahler (moment_lower)

/-- From (4.147) at gradient exponent 2p to the same conclusion at 2q. -/
theorem weighted_lower (a : Slice X) {q t M : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hl : t ≤ L) (hv : a.μ.real univ ≤ V)
    (h : t ^ γ * moment a.μ p a.g ≤ M) :
    t ^ γ * moment a.μ q a.g ≤ L ^ γ * V + M := by
  have hpow := Real.rpow_le_rpow ht hl hγ
  have hb := mul_le_mul hpow hv measureReal_nonneg (Real.rpow_nonneg (ht.trans hl) _)
  have hm := moment_lower (μ := a.μ) hq hqp a.contG a.g_nonneg
  linarith only [mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg ht γ), h, hb]

/-- Corollary 4.16, (4.148). Apply Lemma 4.13 at p−1 (>1 in the
application). The same γ as in (4.147) suffices even if the given trace
bound is at order p+1. A single tolerance can be chosen as the minimum of
the two static tolerances in the combined application. -/
theorem weighted_pressure (a : Slice X) {t M : ℝ}
    (hp : 0 ≤ p) (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hl : t ≤ L)
    (hv : a.μ.real univ ≤ V) (hk : 0 < K) (ha₀ : 0 ≤ A₀) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hs : a.Static (p-1) K A₀ A E)
    (hr : t ^ γ * moment a.μ (p+1) a.R ≤ H)
    (hg : t ^ γ * moment a.μ p a.g ≤ M) :
    t ^ γ * moment a.μ p a.Q ≤ (A₀ * (L ^ γ * V + H) + A * M + L ^ γ * E) / K := by
  have ht' := Real.rpow_nonneg ht γ
  have hpow := Real.rpow_le_rpow ht hl hγ
  have hb := mul_le_mul hpow hv measureReal_nonneg (Real.rpow_nonneg (ht.trans hl) _)
  have hm := moment_lower (μ := a.μ) hp (by linarith : p ≤ p+1) a.contR a.r_nonneg
  have hr' : t ^ γ * moment a.μ p a.R ≤ L ^ γ * V + H := by
    linarith only [mul_le_mul_of_nonneg_left hm ht', hr, hb]
  unfold Slice.Static at hs
  rw [sub_add_cancel] at hs
  rw [le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left hs ht', mul_le_mul_of_nonneg_left hr' ha₀,
    mul_le_mul_of_nonneg_left hg ha, mul_le_mul_of_nonneg_right hpow he]

end PCF.ContinuationEstimates.Pressure
