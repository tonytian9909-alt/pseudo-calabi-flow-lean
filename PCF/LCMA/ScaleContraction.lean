module

public import PCF.LCMA.FiniteAveraging
public import PCF.LCMA.Halving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform choice of parameters in (2.17) and (2.23) -/
@[expose] public section
namespace PCF.LCMA.Averaging

/-- Fix the size of the log perturbation, then shrink the scale
ratio to satisfy both inequalities of (2.17). -/
theorem parameters {B C n : ℝ} (hb : 0 ≤ B) (hc : 0 < C) (hn : 0 ≤ n) :
    ∃ δ q : ℝ, 0 < δ ∧ 0 < q ∧ q < 1 ∧ C * δ + n * q ≤ 1/2 ∧
      0 < δ * Real.log 2 - 2 * B * q := by
  let δ := (1/4 : ℝ) / C
  have hd : 0 < δ := by unfold δ; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨q,hq,lt⟩ := exists_between
    (show (0 : ℝ) < min 1 (min ((1/4)/(n+1)) (δ*Real.log 2/(2*B+1))) by positivity)
  obtain ⟨hq₁,h⟩ := lt_min_iff.mp lt
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  refine ⟨δ,q,hd,hq,hq₁,?_,?_⟩
  · rw [show C * δ = 1/4 from mul_div_cancel₀ _ hc.ne']
    linarith only [hq, (lt_div_iff₀ (by positivity)).mp h₁]
  · linarith only [hq, (lt_div_iff₀ (by positivity)).mp h₂]

/-- A single exponent works for all families satisfying the drop
inequality with the chosen constants. The bound used at each stage
can be any positive upper bound on the whole smaller interval. -/
theorem power_of_drop {X : Type*} {δ q κ : ℝ}
    (hd : 0 < δ) (hq : 0 < q) (hq₁ : q < 1) (hk : 0 < κ) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (f A : ℝ → X → ℝ),
      Drop f (fun t x => δ * Real.log (A t x)) q κ →
      (∀ t, 0 < t → t ≤ 1 → ∀ x, |f t x| ≤ B) →
      (∀ t, 0 < t → t ≤ 1 → ∀ x, 0 < A t x) →
      ∀ C : ℝ, 0 < C → (∀ t, 0 < t → t ≤ 1 → ∀ x, A t x ≤ C) →
        ∀ t, 0 < t → t ≤ 1 → ∀ x, A t x ≤ (2*C) * t ^ η := by
  obtain ⟨a,ha,ha₁,step⟩ := contraction (X := X) hq hq₁ hk B (δ * Real.log 2)
  obtain ⟨η,hη,hη₁,p⟩ := power (X := X) ha ha₁
  refine ⟨η,hη,hη₁,?_⟩
  intro f A drop hf pos C hc cap
  apply p A C hc cap
  intro r hr hr₁ D hD bound v hv hv₁ x
  have v₁ := hv₁.trans ((mul_le_of_le_one_left hr.le ha₁.le).trans hr₁)
  have h := step f _ drop hf (δ * Real.log D) r hr hr₁
    (fun t ht ht₁ y => mul_le_mul_of_nonneg_left
      (Real.log_le_log (pos t ht (ht₁.trans hr₁) y) (bound t ht ht₁ y)) hd.le) v hv hv₁ x
  apply (Real.log_le_log_iff (pos v hv v₁ x) (by positivity : 0 < D/2)).mp
  rw [Real.log_div hD.ne' (by norm_num)]
  rw [← mul_sub] at h
  exact le_of_mul_le_mul_left h hd

end PCF.LCMA.Averaging
