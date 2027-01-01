module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import PCF.LCMA.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iteration of the interior oscillation estimate

Tian–Zheng, arXiv:2612.44063v1, §5.2, Step 2, equations (5.8)–(5.9).
The parameter t of the resolvent is fixed. The variable r scales the balls.
Here M bounds the absolute value of the approximant and K stands for Kₜ.
-/

@[expose] public section

namespace PCF.LCMA

open Filter Topology

variable {a θ C κ γ r₀ r D : ℝ}

/-- Choose γ so that the normalized contraction θ a^(-γ) is strictly below 1. -/
theorem exists_oscillation_exponent (ha : 0 < a) (hθ : θ < 1) (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min 1 κ ∧ θ < a ^ γ := by
  have ht : Tendsto (fun x : ℝ => a ^ x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((Real.continuous_const_rpow ha.ne').tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < min 1 κ :=
    (eventually_lt_nhds (lt_min zero_lt_one hκ)).filter_mono nhdsWithin_le_nhds
  exact (hpos.and (hlt.and (ht.eventually (eventually_gt_nhds hθ)))).exists

/-- Every admissible scale lies on a geometric progression with initial
point in (a r₀, r₀]. In particular O need not be monotone in r. -/
theorem geometric_scale (ha : 0 < a) (ha₁ : a < 1) (hr : 0 < r) (hr₀ : r ≤ r₀) :
    ∃ (n : ℕ) (R : ℝ), a * r₀ < R ∧ R ≤ r₀ ∧ a ^ n * R = r := by
  have h₀ := hr.trans_le hr₀
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr h₀) ((div_le_one h₀).mpr hr₀) ha ha₁
  have hpow := pow_pos ha n
  refine ⟨n, r / a ^ n, (lt_div_iff₀ hpow).mpr ?_, (div_le_iff₀ hpow).mpr ?_,
    mul_div_cancel₀ _ hpow.ne'⟩
  · rw [pow_succ] at hlo
    exact (show a * r₀ * a ^ n = a ^ n * a * r₀ by ring).trans_lt
      ((lt_div_iff₀ h₀).mp hlo)
  · rw [mul_comm]
    exact (div_le_iff₀ h₀).mp hhi

/-- Hypotheses of the iteration. The crude 2M bound is needed only
on the initial range of scales. The second inequality is (5.8). -/
structure OscillationRecurrence (a θ C r₀ M K : ℝ) (O : ℝ → ℝ) : Prop where
  initial : ∀ R, a * r₀ < R → R ≤ r₀ → O R ≤ 2 * M
  step : ∀ s, 0 < s → s ≤ r₀ → O (a * s) ≤ θ * O s + C * (a * s) * K

variable {M K : ℝ} {O : ℝ → ℝ}

/-- A multiple of r^γ is a supersolution of (5.8). The two hypotheses
on D cover the initial range of scales and the inhomogeneous term. -/
theorem OscillationRecurrence.decay (h : OscillationRecurrence a θ C r₀ M K O)
    (ha : 0 < a) (ha₁ : a < 1) (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (h₀ : r₀ ≤ 1) (hM : 0 ≤ M) (hK : 0 ≤ K) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hD : 0 ≤ D) (hbase : 2 ≤ D * (a * r₀) ^ γ)
    (hsource : C * a ^ γ ≤ D * (a ^ γ - θ)) (hr : 0 < r) (hr₀ : r ≤ r₀) :
    O r ≤ D * (M + K) * r ^ γ := by
  obtain ⟨n, R, hR, hR₀, rfl⟩ := geometric_scale ha ha₁ hr hr₀
  have hpos := hr.trans_le hr₀
  have hRpos := (mul_pos ha hpos).trans hR
  clear hr hr₀
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    calc
      _ ≤ 2 * M := h.initial R hR hR₀
      _ ≤ D * (a * r₀) ^ γ * (M + K) :=
        mul_le_mul hbase (le_add_of_nonneg_right hK) hM (by positivity)
      _ ≤ D * R ^ γ * (M + K) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR.le hγ.le) hD)
        (add_nonneg hM hK)
      _ = _ := by ring
  | succ n ih =>
    let s := a ^ n * R
    have hs : 0 < s := mul_pos (pow_pos ha _) hRpos
    have hs₀ : s ≤ r₀ := (mul_le_of_le_one_left hRpos.le
      (pow_le_one₀ ha.le ha₁.le)).trans hR₀
    have has : a * s ≤ (a * s) ^ γ := by
      have has₁ := (mul_le_of_le_one_left hs.le ha₁.le).trans (hs₀.trans h₀)
      simpa using Real.rpow_le_rpow_of_exponent_ge (mul_pos ha hs) has₁ hγ₁
    rw [pow_succ', mul_assoc]
    change O (a * s) ≤ D * (M + K) * (a * s) ^ γ
    calc
      _ ≤ θ * O s + C * (a * s) * K := h.step s hs hs₀
      _ ≤ θ * (D * (M + K) * s ^ γ) + C * (a * s) ^ γ * (M + K) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hθ)
          (mul_le_mul (mul_le_mul_of_nonneg_left has hC) (le_add_of_nonneg_left hM)
            hK (by positivity))
      _ = θ * (D * (M + K) * s ^ γ) + C * a ^ γ * ((M + K) * s ^ γ) := by
        rw [Real.mul_rpow ha.le hs.le]
        ring
      _ ≤ θ * (D * (M + K) * s ^ γ) + D * (a ^ γ - θ) * ((M + K) * s ^ γ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hsource (by positivity))
      _ = _ := by
        rw [Real.mul_rpow ha.le hs.le]
        ring

/-- Uniform version of (5.9). Choose γ and D before the approximant,
its source, or the radius. -/
theorem exists_oscillation_decay (ha : 0 < a) (ha₁ : a < 1)
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hr₀ : 0 < r₀) (h₀ : r₀ ≤ 1) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < min 1 κ ∧ 0 ≤ D ∧
      ∀ (M K : ℝ) (O : ℝ → ℝ), 0 ≤ M → 0 ≤ K →
        OscillationRecurrence a θ C r₀ M K O →
        ∀ r, 0 < r → r ≤ r₀ → O r ≤ D * (M + K) * r ^ γ := by
  obtain ⟨γ, hγ, hγκ, hgap⟩ := exists_oscillation_exponent ha hθ₁ hκ
  let D := max (2 / (a * r₀) ^ γ) (C * a ^ γ / (a ^ γ - θ))
  have hD : 0 ≤ D := le_max_of_le_left (by positivity)
  refine ⟨γ, D, hγ, hγκ, hD, ?_⟩
  intro M K O hM hK h r hr hrle
  exact h.decay ha ha₁ hθ hC h₀ hM hK hγ (lt_min_iff.mp hγκ).1.le hD
    ((div_le_iff₀ (by positivity)).mp (le_max_left _ _))
    ((div_le_iff₀ (sub_pos.mpr hgap)).mp (le_max_right _ _)) hr hrle

/-- Step 3, (5.10), on the fixed background metric space. Take b = c/2
in the ball inclusion from (2.24e). This uses (5.9) up to r₀ and the
supremum bound beyond that range. -/
theorem holder_of_oscillation_decay {X : Type*} [MetricSpace X] {v : X → ℝ}
    {b : ℝ} (hb : 0 < b) (hκ : 0 < κ) (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hv : ∀ x, |v x| ≤ M)
    (hball : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x y, dist x y ≤ b * r ^ κ →
      |v x - v y| ≤ O r)
    (hdecay : ∀ r : ℝ, 0 < r → r ≤ r₀ → O r ≤ D * (M + K) * r ^ γ) :
    HolderBound (γ / κ) (max D (2 / r₀ ^ γ) * (M + K) / b ^ (γ / κ)) v := by
  intro x y
  have hα := div_pos hγ hκ
  by_cases he : x = y
  · simp [he, Real.zero_rpow hα.ne']
  let r := (dist x y / b) ^ κ⁻¹
  have hd : 0 < dist x y / b := div_pos (dist_pos.mpr he) hb
  have hr := Real.rpow_pos_of_pos hd κ⁻¹
  have hscale : r ^ γ = dist x y ^ (γ / κ) / b ^ (γ / κ) := by
    unfold r
    rw [← Real.rpow_mul hd.le, ← div_eq_inv_mul, Real.div_rpow dist_nonneg hb.le]
  rw [div_mul_eq_mul_div, mul_div_assoc, ← hscale]
  rcases le_or_gt r r₀ with hrle | hrgt
  · have hdist : dist x y ≤ b * r ^ κ := by
      unfold r
      rw [Real.rpow_inv_rpow hd.le hκ.ne', mul_div_cancel₀ _ hb.ne']
    exact ((hball r hr hrle x y hdist).trans (hdecay r hr hrle)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hM hK))
        (Real.rpow_nonneg hr.le _))
  · have htwo : 2 ≤ max D (2 / r₀ ^ γ) * r ^ γ := by
      have hD : 0 ≤ max D (2 / r₀ ^ γ) := le_max_of_le_right (by positivity)
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos hr₀ γ)).mp (le_max_right D _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀.le hrgt.le hγ.le) hD)
    have htri := abs_sub_le (v x) 0 (v y)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    rw [mul_right_comm]
    exact htri.trans ((add_le_add (hv x) (hv y)).trans
      ((two_mul M).symm.trans_le (mul_le_mul htwo (le_add_of_nonneg_right hK) hM
        (zero_le_two.trans htwo))))

end PCF.LCMA
