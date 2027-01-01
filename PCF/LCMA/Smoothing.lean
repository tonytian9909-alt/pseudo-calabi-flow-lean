module

public import PCF.LCMA.Trace
public import PCF.LCMA.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From oscillation to the uniform smoothing estimate

Tian–Zheng, §§5.2, Steps 2–3. The radius in Claim 5.8 is chosen before v,
the source bound K, the metric and the resolvent time. Only a positive
lower bound for the volume of balls at that fixed radius is needed.
-/

@[expose] public section
namespace PCF.LCMA

/-- A common lower bound on the squared L² norm from a ball on which
the absolute value is at least m. The background volume is fixed. -/
def BallLower {X : Type*} [MetricSpace X] (vol : ℝ → ℝ) (v : X → ℝ) (L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ p : X, ∀ m : ℝ, 0 ≤ m →
    (∀ y, dist p y ≤ r → m ≤ |v y|) → vol r * m ^ 2 ≤ L

/-- Uniform constants from (5.8), ball comparison, (5.11) and (2.26a). -/
structure ScaleParameters where
  a : ℝ
  θ : ℝ
  C : ℝ
  r₀ : ℝ
  b : ℝ
  κ : ℝ
  P : ℝ
  a_pos : 0 < a
  a_lt : a < 1
  θ_nn : 0 ≤ θ
  θ_lt : θ < 1
  C_nn : 0 ≤ C
  r_pos : 0 < r₀
  r_le : r₀ ≤ 1
  b_pos : 0 < b
  κ_pos : 0 < κ
  P_nn : 0 ≤ P

structure Scales extends ScaleParameters where
  vol : ℝ → ℝ
  vol_pos : ∀ r, 0 < r → r ≤ 1 → 0 < vol r

variable {X : Type*} [MetricSpace X]

/-- Inputs for one approximation v. L is its squared L² norm and
M its attained absolute maximum. O is measured at geometric scales. -/
def ScaleBounds (s : Scales) (v : X → ℝ) (K : ℝ) : Prop :=
  ∃ M L : ℝ, ∃ O : ℝ → ℝ, (∀ x, |v x| ≤ M) ∧ (∃ p, |v p| = M) ∧
    L ≤ s.P * K * M ∧ BallLower s.vol v L ∧
    OscillationRecurrence s.a s.θ s.C s.r₀ M K O ∧
    ∀ r : ℝ, 0 < r → r ≤ s.r₀ → ∀ x y, dist x y ≤ s.b * r ^ s.κ →
      |v x - v y| ≤ O r

/-- A single radius suffices for every maximum with M > K. -/
theorem small_radius {α : ℝ} (ha : 0 < α) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 * B * r ^ α ≤ 1/2 := by
  obtain ⟨ε, hp, he⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) (2 * |B|)
  have h := lt_min hp zero_lt_one
  refine ⟨(min ε 1) ^ α⁻¹, Real.rpow_pos_of_pos h _,
    Real.rpow_le_one h.le (min_le_right _ _) (inv_pos.mpr ha).le, ?_⟩
  rw [Real.rpow_inv_rpow h.le ha.ne']
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self B) (by norm_num))
    (min_le_left _ _) h.le (by positivity)).trans he.le

/-- Claim 5.8. A uniform small ball carries at least half the maximum.
The case M ≤ K includes the zero solution, without any division by M. -/
theorem max_bound {v : X → ℝ} {α B M L K r : ℝ} (s : Scales)
    (ha : 0 < α) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hsmall : 2 * B * r ^ α ≤ 1/2)
    (hmax : ∃ p, |v p| = M) (hen : L ≤ s.P * K * M)
    (hl : BallLower s.vol v L) (hh : HolderBound α (B * (M + K)) v) :
    M ≤ max 1 (4 * s.P / s.vol r) * K := by
  rcases le_or_gt M K with h | h
  · exact h.trans (le_mul_of_one_le_left hk (le_max_left _ _))
  obtain ⟨p, hp⟩ := hmax
  have hm := hk.trans_lt h
  have hball := hl r hr hr₁ p (M/2) (half_pos hm).le (by
    intro y hy
    have hosc : |v p - v y| ≤ M/2 := by
      calc
        _ ≤ B * (M + K) * dist p y ^ α := hh p y
        _ ≤ B * (M + M) * r ^ α :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hb)
            (Real.rpow_le_rpow dist_nonneg hy ha.le) (by positivity) (by positivity)
        _ ≤ M/2 := by linarith only [mul_le_mul_of_nonneg_left hsmall hm.le]
    have htri := abs_sub_le (v p) (v y) 0
    rw [sub_zero, sub_zero, hp] at htri
    linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hk)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (s.vol_pos r hr hr₁)).mpr
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hball, hen]

/-- The exponent and constant in (1.4a) are selected before v and K. -/
theorem Scales.smoothing (s : Scales) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ D ∧ ∀ (v : X → ℝ) (K : ℝ), 0 ≤ K →
      ScaleBounds s v K → (∀ x, |v x| ≤ D * K) ∧ HolderBound α (D * K) v := by
  obtain ⟨γ, A, hg, hg₁, hA, decay⟩ := exists_oscillation_decay
    s.a_pos s.a_lt s.θ_nn s.θ_lt s.C_nn s.κ_pos s.r_pos s.r_le
  let α := γ / s.κ
  have ha : 0 < α := div_pos hg s.κ_pos
  have ha₁ : α < 1 := (div_lt_one s.κ_pos).mpr (lt_min_iff.mp hg₁).2
  let B := max A (2 / s.r₀ ^ γ) / s.b ^ α
  have hb : 0 ≤ B := div_nonneg (le_max_of_le_left hA) (Real.rpow_nonneg s.b_pos.le _)
  obtain ⟨r, hr, hr₁, hsmall⟩ := small_radius ha B
  let N := max 1 (4 * s.P / s.vol r)
  let D := max N (B * (N + 1))
  have hN : 0 ≤ N := le_max_of_le_left zero_le_one
  refine ⟨α, D, ha, ha₁, le_max_of_le_left hN, ?_⟩
  intro v K hk input
  obtain ⟨M, L, O, hv, hp, hen, hl, ho, ball⟩ := input
  have hm : 0 ≤ M := by
    obtain ⟨p, h⟩ := hp
    exact (abs_nonneg _).trans_eq h
  have hh : HolderBound α (B * (M + K)) v := by
    unfold B
    rw [div_mul_eq_mul_div]
    exact holder_of_oscillation_decay s.b_pos s.κ_pos hg s.r_pos hm hk hv ball
      (decay M K O hm hk ho)
  have bound : M ≤ N * K := max_bound s ha hb hk hr hr₁ hsmall hp hen hl hh
  refine ⟨fun x => (hv x).trans (bound.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hk)), ?_⟩
  intro x y
  apply (hh x y).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hk)
  linarith only [mul_le_mul_of_nonneg_left bound hb]

/-- Two resolvent images at each scale. The last argument specifies the
estimates needed on the approximant v, for the chosen fixed data s. -/
def ResolventFamily {H S : Type*} (d : Family H X)
    (regular : S → ℝ → (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ s : S, ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
    ∀ h : H, (∀ x, |d.F h x| ≤ B) → ∀ u f : X → ℝ, d.mean u = 0 → d.solves h u f →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ v w : X → ℝ,
    PositiveOnPair (fun x => -(Real.exp (d.F h x) * f x))
      (fun x => Real.exp (d.F h x) * d.trace h x) (u - v) w ∧
    (∀ x, w x ≤ C * t ^ η) ∧ regular s t u v

/-- For the approximant, ask for (5.8), ball comparison and energy data. -/
def ScaleResolvent {H : Type*} (d : Family H X) : Prop :=
  ResolventFamily d fun (s : Scales) t u v =>
    ∀ E : ℝ, 0 ≤ E → (∀ x, |u x - v x| ≤ E) → ScaleBounds s v (t⁻¹ * E)

theorem ScaleResolvent.uniform {H : Type*} {d : Family H X} (h : ScaleResolvent d) :
    UniformResolvent d := by
  intro B hb
  obtain ⟨s, η, C, he, he₁, hc, hv⟩ := h B hb
  obtain ⟨α, D, ha, ha₁, hd, smooth⟩ := s.smoothing (X := X)
  refine ⟨α, η, C, D, ha, ha₁, he, he₁, hc, hd, ?_⟩
  intro g hg u f hu hf t ht ht₁
  obtain ⟨v, w, hp, htr, hscale⟩ := hv g hg u f hu hf t ht ht₁
  refine ⟨v, w, hp, htr, ?_⟩
  intro E hE herr
  rw [mul_assoc]
  exact smooth v _ (by positivity) (hscale E hE herr)

end PCF.LCMA
