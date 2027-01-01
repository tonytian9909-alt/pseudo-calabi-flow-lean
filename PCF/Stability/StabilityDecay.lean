module

public import PCF.Stability.StabilityGap
public import PCF.C0Estimate.ScalarComparison
public import PCF.Convergence.ScalarRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Velocity energies, Chen–Zheng (8.1)–(8.13)

Keep a damping term at every order. An estimate of the form
μₗ′ ≤ C μ₀ with a decaying right hand side would only prove boundedness.
All estimates may start at a strictly positive time.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set

/-- Integrated terms at one time. The two pressure pairings are real
parts, and the signed volume term uses Δψ̇ = −(S−S̄). -/
structure Variation (derivative pure : ℝ) where
  mixed : ℝ
  ricci : ℝ
  tensor : ℝ
  pressure : ℝ
  volume : ℝ
  /-- Before using the differentiated pressure equation, (8.3). -/
  evolution : derivative = tensor - ricci - pure - mixed + 2 * pressure + volume
  /-- Harmonic Ricci representative paired against the velocity, (8.4). -/
  harmonic : pressure = ricci - tensor
  commutation : mixed = pure + ricci

theorem Variation.identity {d p : ℝ} (v : Variation d p) :
    d = -2*p - v.tensor + v.volume := by
  linarith only [v.evolution, v.harmonic, v.commutation]

/-- A common smallness budget for the two contractions in (8.1). -/
theorem Variation.absorb {d p c b u : ℝ} (v : Variation d p)
    (gap : c*u ≤ p) (hu : 0 ≤ u) (small : b ≤ c)
    (error : |v.tensor| + |v.volume| ≤ b*u) : d ≤ -c*u := by
  linarith only [v.identity, gap, error, mul_le_mul_of_nonneg_right small hu,
    neg_le_abs v.tensor, le_abs_self v.volume]

/-- Only this scalar differential inequality is used by the moment
iteration. It is derived separately from the Lichnerowicz estimate. -/
def Damped (f : ℝ → ℝ) (s c : ℝ) : Prop :=
  ContinuousOn f (Ici s) ∧ ∀ t, s < t → ∃ d, HasDerivAt f d t ∧ d ≤ -c * f t

variable {f g : ℝ → ℝ} {s c : ℝ}

theorem Damped.bound (h : Damped f s c) {t : ℝ} (ht : s ≤ t) :
    f t ≤ f s * Real.exp (-c * (t-s)) := by
  rw [mul_comm]
  exact Estimates.exp_bound_of_deriv f ht (h.1.mono Icc_subset_Ici_self)
    (fun x hx => h.2 x hx.1)

/-- Carry an auxiliary multiple of μ₁, and lose only a factor two
in the exponent even if the interpolation constants depend on order. -/
theorem Damped.forced (h : Damped f s c) (hc : 0 < c)
    (hf : ∀ t, s ≤ t → 0 ≤ f t) (hg : ContinuousOn g (Ici s)) (gn : ∀ t, s ≤ t → 0 ≤ g t)
    {D : ℝ} (hD : 0 ≤ D)
    (evol : ∀ t, s < t → ∃ d, HasDerivAt g d t ∧ d ≤ -c*g t + D*f t) :
    ∀ t, s ≤ t → g t ≤ (g s + (2*D/c)*f s) * Real.exp (-(c/2)*(t-s)) := by
  let a := 2*D/c
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by norm_num) hD) hc.le
  have aux : Damped (fun t => g t + a * f t) s (c/2) := by
    refine ⟨hg.add (continuousOn_const.mul h.1), ?_⟩
    intro t ht
    obtain ⟨d, hd, le⟩ := evol t ht
    obtain ⟨e, he, le'⟩ := h.2 t ht
    refine ⟨_, hd.add (he.const_mul a), ?_⟩
    have ca : a*c = 2*D := div_mul_cancel₀ _ hc.ne'
    dsimp only
    linarith only [le, mul_le_mul_of_nonneg_left le' ha,
      congrArg (fun x : ℝ => x * f t) ca, mul_nonneg hc.le (gn t ht.le)]
  intro t ht
  exact (le_add_of_nonneg_right (mul_nonneg ha (hf t ht))).trans (aux.bound ht)

/-- The spatially normalized velocity is an admissible test because
the Futaki functional vanishes. The square gradient has the same
normalization as the Rayleigh quotient. -/
theorem kinetic {V Z : Type*} (a : Rayleigh V Z) {v : ℝ → V} {b : ℝ → ℝ}
    (nonneg : ∀ t, s ≤ t → 0 ≤ f t)
    (energy : ∀ t, s ≤ t → a.grad (v t) = f t)
    (gap : ∀ w, a.admissible w → c * a.grad w ≤ a.pure w)
    (smooth : ContinuousOn f (Ici s))
    (normal : ∀ t, s < t → a.mean (v t) = 0)
    (futaki : ∀ t, s < t → ∀ z, a.pairing (v t) z = 0)
    (variation : ∀ t, s < t → ∃ d, HasDerivAt f d t ∧
      ∃ w : Variation d (a.pure (v t)), |w.tensor| + |w.volume| ≤ b t * f t)
    (small : ∀ t, s < t → b t ≤ c) :
    Damped f s c := by
  refine ⟨smooth, ?_⟩
  intro t ht
  obtain ⟨d, hd, w, hw⟩ := variation t ht
  have le := gap _ ⟨normal t ht, futaki t ht⟩
  rw [energy t ht.le] at le
  exact ⟨d, hd, w.absorb le (nonneg t ht.le) (small t ht) hw⟩

/-- Integrated differential inequality before interpolation in Lemma 8.3.
No derivative or value at the initial time of the original flow occurs. -/
structure Moments (μ : ℕ → ℝ → ℝ) (s : ℝ) : Prop where
  nonneg : ∀ k t, s ≤ t → 0 ≤ μ k t
  poincare : ∃ P : ℝ, 0 ≤ P ∧ ∀ t, s ≤ t → μ 0 t ≤ P * μ 1 t
  continuous : ∀ k, 2 ≤ k → ContinuousOn (μ k) (Ici s)
  higher : ∀ k, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t, s < t → ∃ d, HasDerivAt (μ k) d t ∧ d ≤ C * μ k t - μ (k+1) t
  interpolation : ∀ k, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ t, s ≤ t → μ k t ≤ ε * μ (k+1) t + D * μ 1 t

namespace Moments
variable {μ : ℕ → ℝ → ℝ} (m : Moments μ s)
include m

theorem damped_high (hc : 0 < c) (kin : Damped (μ 1) s c) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, s ≤ t → μ k t ≤ C * Real.exp (-(c/2)*(t-s)) := by
  obtain ⟨A, hA, dA⟩ := m.higher k hk
  have hp := add_pos_of_nonneg_of_pos hA hc
  obtain ⟨D, hD, h⟩ := m.interpolation k hk _ (inv_pos.mpr hp)
  have hAD := mul_nonneg hp.le hD
  refine ⟨_, add_nonneg (m.nonneg k s le_rfl) (mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hAD) hc.le) (m.nonneg 1 s le_rfl)),
    kin.forced hc (m.nonneg 1) (m.continuous k hk) (m.nonneg k) hAD ?_⟩
  intro t ht
  obtain ⟨d, hd, he⟩ := dA t ht
  have aux := mul_le_mul_of_nonneg_left (h t ht.le) hp.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at aux
  exact ⟨d, hd, by linarith only [aux, he]⟩

theorem decay (hc : 0 < c) (kin : Damped (μ 1) s c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, s ≤ t → μ k t ≤ C * Real.exp (-(c/2)*(t-s)) := by
  have hn := m.nonneg 1 s le_rfl
  have one (t : ℝ) (ht : s ≤ t) : μ 1 t ≤ μ 1 s * Real.exp (-(c/2)*(t-s)) :=
    (kin.bound ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht))) hn)
  match k with
  | 0 =>
    obtain ⟨P, hp, hP⟩ := m.poincare
    exact ⟨_, mul_nonneg hp hn, fun t ht =>
      (hP t ht).trans ((mul_le_mul_of_nonneg_left (one t ht) hp).trans_eq
        (mul_assoc _ _ _).symm)⟩
  | 1 => exact ⟨_, hn, one⟩
  | k+2 => exact m.damped_high hc kin _ (Nat.le_add_left _ _)

/-- A single sufficiently high Sobolev norm gives uniform speed decay.
The same argument works at every order with the same exponent. -/
theorem speed (hc : 0 < c) (kin : Damped (μ 1) s c) {X : Type*}
    (v : ℝ → X → ℝ) (k : ℕ) {S : ℝ} (hS : 0 ≤ S)
    (sobolev : ∀ t, s ≤ t → ∀ x, (v t x)^2 ≤ S * (μ 0 t + μ k t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, s ≤ t → ∀ x,
      |v t x| ≤ C * Real.exp (-(c/4)*(t-s)) := by
  obtain ⟨A, ha, hA⟩ := m.decay hc kin 0
  obtain ⟨B, hb, hB⟩ := m.decay hc kin k
  refine ⟨_, Real.sqrt_nonneg (S * (A+B)), ?_⟩
  intro t ht x
  have h := (sobolev t ht x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hA t ht) (hB t ht)) hS)
  rw [← add_mul, ← mul_assoc, ← sq_abs] at h
  have bound := Estimates.half_rate_of_sq (mul_nonneg hS (add_nonneg ha hb)) h
  rwa [show c/2/2 = c/4 by ring] at bound

end Moments
end PCF.ParabolicTheory.Stability
