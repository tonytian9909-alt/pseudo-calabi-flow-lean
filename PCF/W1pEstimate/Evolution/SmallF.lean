module

public import PCF.W1pEstimate.Evolution.SmallAbsorption
public import PCF.W1pEstimate.Evolution.SmallSlice
public import PCF.W1pEstimate.Evolution.SmallTime
import Mathlib.Tactic.Linarith

/-! # Weighted gradient moments for small log density

Cheng–Tian, Lemma 4.19 and Theorem 4.4.

This module uses the moving-volume bound, the elliptic estimates (4.7),
(4.203), continuity and the integrated evolution inequality (4.206).
SmallTest and SmallStatic derive these estimates from earlier tests.
The hypothesis (4.174) is uniform in space **and time**.

The argument keeps exp(K F²) inside the differentiated moment. Equivalence
of weighted and unweighted moments alone would not justify differentiating
the unweighted one in (4.210). We remove the weight only after (4.211).
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open MeasureTheory Set

/-- Upper bounds chosen at |F| ≤ 1. The pressure coefficient incorporates
a uniform C⁰ bound for P, as required by Lemma 4.18. -/
structure Constants (p : ℝ) where
  V : ℝ
  A : ℝ
  D : ℝ
  C : ℝ
  hp : 1 < p
  volume_pos : 0 < V
  trace_nonneg : 0 ≤ A
  pressure_nonneg : 0 ≤ D
  evolution_nonneg : 0 ≤ C

variable {p : ℝ}
namespace Constants
variable (c : Constants p)

include c in
theorem pos : 0 < p := zero_lt_one.trans c.hp

def shifted : ℝ := (2 : ℝ) ^ (p+1) * (c.V + c.A)

/-- Coefficient after substitution of both elliptic estimates. -/
def cost : ℝ := mixedCoeff p c.C * (1 + c.D) * (1 + c.shifted)

def K : ℝ := 2 * (1 / (2 * (p-1))) + 2 * (c.cost + 1)

def δ : ℝ := threshold c.K

theorem shifted_nonneg : 0 ≤ c.shifted :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg c.volume_pos.le c.trace_nonneg)

theorem cost_nonneg : 0 ≤ c.cost :=
  mul_nonneg (mul_nonneg (mixedCoeff_nonneg c.pos.le c.evolution_nonneg)
    (add_nonneg zero_le_one c.pressure_nonneg)) (add_nonneg zero_le_one c.shifted_nonneg)

theorem K_large : 2 * (c.cost + 1) ≤ c.K :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (one_div_nonneg.mpr
    (mul_nonneg (by norm_num) (sub_nonneg.mpr c.hp.le))))

theorem K_pos : 0 < c.K := by linarith only [c.K_large, c.cost_nonneg]

theorem K_lower : 2 * (1 / (2 * (p-1))) ≤ c.K :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg c.cost_nonneg zero_le_one))

theorem δ_pos : 0 < c.δ := threshold_pos c.K_pos

theorem δ_le_one : c.δ ≤ 1 := min_le_left _ _

/-- The higher moment appearing on both right-hand sides is absorbed
using K, after all coefficients have been fixed. -/
theorem absorb {Z R A P : ℝ} (hZ : 0 ≤ Z) (hR : R ≤ Z)
    (ha : A ≤ c.shifted * (R + 1)) (hd : P ≤ c.D * (A + R)) :
    -(c.K / 2) * Z + mixedCoeff p c.C * (Z + A + P) ≤ -Z + c.cost := by
  have h1 : Z + A ≤ (1 + c.shifted) * (Z + 1) := by
    linarith only [ha, mul_le_mul_of_nonneg_left hR c.shifted_nonneg]
  have h2 : P ≤ c.D * (Z + A) := by
    linarith only [hd, mul_le_mul_of_nonneg_left hR c.pressure_nonneg]
  have h3 : Z + A + P ≤ (1 + c.D) * ((1 + c.shifted) * (Z + 1)) := by
    linarith only [h2, mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one c.pressure_nonneg)]
  have h4 : mixedCoeff p c.C * (Z + A + P) ≤ c.cost * (Z + 1) := by
    unfold cost
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (mixedCoeff_nonneg c.pos.le c.evolution_nonneg)
  linarith only [h4, mul_le_mul_of_nonneg_right c.K_large hZ]

end Constants

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- The trace in (4.7) has no shift by 1. The pressure estimate is the
one proved in (4.203), at exponent p+1 on the **squared** gradient. -/
structure SliceBounds (c : Constants p) (s : Slice X) : Prop where
  volume : s.μ.real univ ≤ c.V
  trace : (∫ x, s.tr x ^ (p+1) ∂s.μ) ≤ c.A * (s.raw (2*(p+1)) + 1)
  pressure : s.pressureMoment (p+1) ≤ c.D * (s.traceMoment (p+1) + s.raw (2*(p+1)))

namespace Slice
variable (s : Slice X)

def integrand (p K C v : ℝ) (x : X) : ℝ :=
  source p K C v (s.u K x) (Real.exp (K * s.F x ^ 2))
    (s.gradF x ^ 2) (1 + s.tr x) (s.gradP x ^ 2)

/-- (4.206), with G and H the nonnegative Dirichlet and Hessian integrals.
The geometric differentiation and integration by parts are inputs. -/
def Tested (p K C v d : ℝ) : Prop :=
  ∃ G H : ℝ, 0 ≤ G ∧ 0 ≤ H ∧
    d ≤ -(p * (p-1) / 8) * G - (1/8) * H + ∫ x, s.integrand p K C v x ∂s.μ

theorem integrand_cont {p : ℝ} (hp : 1 < p) (K C v : ℝ) :
    Continuous (s.integrand p K C v) := by
  have hu := (s.u_cont K).rpow_const (p := p) fun _ => Or.inr (zero_le_one.trans hp.le)
  have hu' := (s.u_cont K).rpow_const (p := p-1) fun _ => Or.inr (sub_nonneg.mpr hp.le)
  have he : Continuous fun x => Real.exp (K * s.F x ^ 2) :=
    (continuous_const.mul (s.contF.pow 2)).rexp
  have ha : Continuous fun x => 1 + s.tr x := continuous_const.add s.contTr
  have hg := s.contGradF.pow 2
  have hb := s.contGradP.pow 2
  have h₁ : Continuous fun x => p * s.u K x ^ p *
      (-(2*K - 16*K^2*v^2 - 1/(2*(p-1))) * s.gradF x ^ 2 + C * (2*K*v+1)*(1+s.tr x)) :=
    (continuous_const.mul hu).mul ((continuous_const.mul hg).add (continuous_const.mul ha))
  exact (((h₁.add (((continuous_const.mul hu').mul he).mul (ha.pow 2))).add
    ((continuous_const.mul hu).mul ha)).add
    (((continuous_const.mul hu').mul he).mul (ha.pow 2))).add
    (((continuous_const.mul hu).mul he).mul hb)

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- (4.208), with an explicit coefficient and the same weighted moment. -/
theorem mixed_bound (c : Constants p) {d : ℝ} (hf : ∀ x, |s.F x| ≤ c.δ)
    (ht : s.Tested p c.K c.C c.δ d) :
    d ≤ -(c.K / 2) * s.moment c.K (p+1) + mixedCoeff p c.C *
      (s.moment c.K (p+1) + s.traceMoment (p+1) + s.pressureMoment (p+1)) := by
  obtain ⟨G, H, hG, hH, hd⟩ := ht
  have hp := c.pos
  have hp1 := c.hp
  have h0 : d ≤ ∫ x, s.integrand p c.K c.C c.δ x ∂s.μ := by
    linarith only [hd, hH, show 0 ≤ p * (p-1) / 8 * G by positivity]
  have hr : 0 ≤ p + 1 := by positivity
  have hZ := s.integrable_power (s.u_cont c.K) hr
  have hA := s.integrable_power (show Continuous fun x => 1 + s.tr x from
    continuous_const.add s.contTr) hr
  have hP := s.integrable_power (s.contGradP.pow 2) hr
  have h1 := hZ.const_mul (-(c.K / 2))
  have h2 := ((hZ.add hA).add hP).const_mul (mixedCoeff p c.C)
  have hi := integral_mono (s.integrable (s.integrand_cont c.hp c.K c.C c.δ)) (h1.add h2)
  rw [integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_add' (hZ.add hA) hP,
    integral_add' hZ hA] at hi
  refine h0.trans (hi ?_)
  intro x
  exact source_le c.hp c.K_pos c.K_lower c.evolution_nonneg c.δ_pos.le le_rfl
    (s.u_nonneg c.K x) (weight_le_two c.K_pos c.δ_pos.le le_rfl (hf x)) (sq_nonneg _) rfl
    (add_nonneg zero_le_one (s.tr_nonneg x)) (sq_nonneg _)

/-- (4.209) after a quantitative choice of K. -/
theorem absorbed (c : Constants p) {d : ℝ} (hf : ∀ x, |s.F x| ≤ c.δ)
    (hs : SliceBounds c s) (ht : s.Tested p c.K c.C c.δ d) :
    d ≤ -s.moment c.K (p+1) + c.cost := by
  have hp := c.pos
  have hr : 0 < p + 1 := by positivity
  exact (s.mixed_bound c hf ht).trans (c.absorb (s.moment_nonneg _ _)
    (s.raw_le_moment hr.le c.K_pos.le) (s.shifted_trace hr hs.volume c.volume_pos.le hs.trace)
    hs.pressure)

/-- Riccati inequality for y = ∫uᵖ, leaving its weight unchanged. -/
theorem riccati (c : Constants p) {d : ℝ} (hf : ∀ x, |s.F x| ≤ c.δ)
    (hs : SliceBounds c s) (ht : s.Tested p c.K c.C c.δ d) :
    d ≤ -damping p c.V * s.moment c.K p ^ (1 + p⁻¹) + c.cost := by
  linarith only [s.absorbed c hf hs ht, s.higher_moment c.K c.pos c.volume_pos hs.volume]

end Slice

/-- Geometry still to be supplied by the flow. The constants are fixed
before choosing a trajectory or a time horizon. Only one weight is tested.
No bound for the initial gradient occurs. -/
structure Evolution (c : Constants p) (σ : ℝ → Slice X) (T : ℝ) : Prop where
  continuous : ContinuousOn (fun t => (σ t).moment c.K p) (Ico 0 T)
  elliptic : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ 1) → SliceBounds c (σ t)
  tested : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ c.δ) →
    ∃ d, HasDerivAt (fun r => (σ r).moment c.K p) d t ∧ (σ t).Tested p c.K c.C c.δ d

/-- The full space-time smallness assumption (4.174). -/
def SmallOn (σ : ℝ → Slice X) (T δ : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x, |(σ t).F x| ≤ δ

/-- Constants depending only on the fixed estimates and the indicated times. -/
def Constants.bound (c : Constants p) (T : ℝ) : ℝ :=
  slopeBound p (damping p c.V) c.cost T

def Constants.interior (c : Constants p) (T ε q : ℝ) : ℝ :=
  (c.V + c.bound T / ε ^ p) ^ q⁻¹

variable {c : Constants p} {σ : ℝ → Slice X} {T : ℝ}

namespace Evolution
variable (h : Evolution c σ T) (hf : SmallOn σ T c.δ)
include h hf

theorem on_slice {t : ℝ} (ht : t ∈ Ioo 0 T) : SliceBounds c (σ t) :=
  h.elliptic t ht fun x => (hf t ⟨ht.1.le, ht.2⟩ x).trans c.δ_le_one

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- (4.211) and the mean value theorem give a stronger factor of t. -/
theorem weighted (t : ℝ) (ht : t ∈ Ioo 0 T) :
    t ^ p * (σ t).moment c.K p ≤ c.bound T := by
  apply time_weight c.pos (damping_pos c.volume_pos) c.cost_nonneg h.continuous
    (fun r _ => (σ r).moment_nonneg _ _) _ t ht
  intro r hr
  have hfr := hf r ⟨hr.1.le, hr.2⟩
  obtain ⟨d, hd, hs⟩ := h.tested r hr hfr
  exact ⟨d, hd, (σ r).riccati c hfr (h.on_slice hf hr) hs⟩

theorem raw_weighted (t : ℝ) (ht : t ∈ Ioo 0 T) :
    t ^ p * (σ t).raw (2*p) ≤ c.bound T :=
  (mul_le_mul_of_nonneg_left ((σ t).raw_le_moment c.pos.le c.K_pos.le)
    (Real.rpow_nonneg ht.1.le p)).trans (h.weighted hf t ht)

/-- Lemma 4.19, (4.204), with moving volume. -/
theorem weighted_moment_bound (t : ℝ) (ht : t ∈ Ioo 0 T) :
    t ^ (p+1) * (σ t).raw (2*p) ≤ T * c.bound T := by
  have hw := h.raw_weighted hf t ht
  have hn := mul_nonneg (Real.rpow_nonneg ht.1.le p) ((σ t).raw_nonneg (2*p))
  rw [Real.rpow_add_one ht.1.ne', mul_comm (t ^ p), mul_assoc]
  exact mul_le_mul ht.2.le hw hn (ht.1.le.trans ht.2.le)

/-- Remark 4.20. For a requested q one only needs q ≤ 2p. In particular,
when 1 < q ≤ 2 we can take p = q instead of the inadmissible p = q/2. -/
theorem lower {q ε : ℝ} (hq : 0 < q) (hqp : q ≤ 2*p) (he : 0 < ε)
    (t : ℝ) (ht : t ∈ Ico ε T) : (σ t).gradNorm q ≤ c.interior T ε q := by
  have ht' : t ∈ Ioo 0 T := ⟨he.trans_le ht.1, ht.2⟩
  have hraw : (σ t).raw (2*p) ≤ c.bound T / ε ^ p := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos he p), mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he.le ht.1 c.pos.le)
      ((σ t).raw_nonneg _)).trans (h.raw_weighted hf t ht')
  exact Real.rpow_le_rpow ((σ t).raw_nonneg q)
    (((σ t).lower_moment hq hqp).trans (add_le_add (h.on_slice hf ht').volume hraw))
    (inv_nonneg.mpr hq.le)

end Evolution

variable [CompactSpace X] [OpensMeasurableSpace X]

/-- Theorem 4.4, conditional only on the stated elliptic and evolution inputs.
The threshold is independent of T and ε. The estimate uses p itself as the
auxiliary exponent of Lemma 4.19. -/
theorem gradient_of_small_log_density (c : Constants p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ε : ℝ, 0 < ε → ε < T → ∃ B : ℝ,
      ∀ σ : ℝ → Slice X, Evolution c σ T → SmallOn σ T δ →
      ∀ t ∈ Ico ε T, (σ t).gradNorm p ≤ B := by
  refine ⟨c.δ, c.δ_pos, fun T ε he _ => ⟨c.interior T ε p, ?_⟩⟩
  intro σ h hf
  exact h.lower hf c.pos (by linarith only [c.pos]) he

end PCF.ContinuationEstimates.SmallF
