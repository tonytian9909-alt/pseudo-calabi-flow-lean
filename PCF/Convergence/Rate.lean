module

public import Mathlib.Algebra.Group.Action.Defs
public import PCF.Convergence.ScalarRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Returning to the original coordinates with a common rate

Tian–Zheng, arXiv:2612.44063v1, end of the proof of Theorem 6.6.
The stability input is at one fixed time and with one fixed automorphism.
The constants may depend on the derivative order, whereas the exponent
is chosen before that order.
-/

@[expose] public section
noncomputable section
namespace PCF.Flow

/-- Errors of normalized potentials and of their associated metrics.
Each argument k is the order of the corresponding background Cᵏ norm. -/
structure Errors (H : Type*) where
  potential : ℕ → H → H → ℝ
  metric : ℕ → H → H → ℝ
  potential_nonneg : ∀ k x y, 0 ≤ potential k x y
  metric_nonneg : ∀ k x y, 0 ≤ metric k x y

variable {H : Type*}

def Errors.total (q : Errors H) (k : ℕ) (x y : H) : ℝ :=
  q.potential (k + 2) x y + q.metric k x y

/-- The rate in Theorem 6.6 is uniform over all k. -/
def Exponential (q : Errors H) (φ : ℝ → H) (l : H) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    q.total k (φ t) l ≤ C * Real.exp (-δ * t)

/-- Input after stability, elliptic estimates and normalization. Only order
zero has a prescribed decay rate. Smooth convergence supplies the other bounds. -/
def StableTail (q : Errors H) (φ : ℝ → H) (l : H) (s : ℝ) : Prop :=
  (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, s ≤ t →
    q.potential 0 (φ t) l ≤ C₀ * Real.exp (-δ₀ * (t - s))) ∧
  (∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, s ≤ t → q.potential n (φ t) l ≤ B)

export PCF.Estimates (normalized_error_le half_rate_of_sq extend_rate)

/-- Analytic comparison inequalities used separately from dynamical stability.
The interpolation bound uses order 2k+4 for a Cᵏ⁺² potential estimate. -/
structure RateInputs (G : Type*) [Group G] {H : Type*} [MulAction G H]
    (q : Errors H) (φ : ℝ → H) : Prop where
  fixed : ∀ g : G, ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H,
    q.total k (g • x) (g • y) ≤ K * q.total k x y
  bounded : ∀ l : H, ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ s → q.total k (φ t) l ≤ B
  interpolate : ∀ k : ℕ, ∃ I : ℝ, 0 ≤ I ∧ ∀ x y : H,
    q.potential (k + 2) x y ^ 2 ≤ I * (q.potential 0 x y * q.potential (2*k + 4) x y)
  metric_control : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : H,
    q.metric k x y ≤ K * q.potential (k + 2) x y

variable {G : Type*} [Group G] [MulAction G H] {q : Errors H} {φ : ℝ → H}

/-- Tail interpolation uses no control of higher derivatives at time zero
and no comparison under pullback. In particular it applies to rough data
once positive-time smoothing has been proved. -/
theorem tail_rate_of_interpolation {ψ : ℝ → H} {s : ℝ} {l : H}
    (interpolate : ∀ k : ℕ, ∃ I : ℝ, 0 ≤ I ∧ ∀ t : ℝ, s ≤ t →
      q.potential (k + 2) (ψ t) l ^ 2 ≤ I * (q.potential 0 (ψ t) l * q.potential (2*k + 4) (ψ t) l))
    (metric_control : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, s ≤ t →
      q.metric k (ψ t) l ≤ K * q.potential (k + 2) (ψ t) l)
    (h : StableTail q ψ l s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, s ≤ t →
      q.total k (ψ t) l ≤ C * Real.exp (-δ * (t - s)) := by
  obtain ⟨⟨δ₀, hδ, C₀, hC₀, hzero⟩, hhigh⟩ := h
  refine ⟨δ₀ / 2, half_pos hδ, ?_⟩
  intro k
  obtain ⟨B, hB, hb⟩ := hhigh (2*k + 4)
  obtain ⟨I, hI, hi⟩ := interpolate k
  obtain ⟨K, hK, hk⟩ := metric_control k
  let M := I * (C₀ * B)
  have hM : 0 ≤ M := mul_nonneg hI (mul_nonneg hC₀ hB)
  have hK' := add_nonneg zero_le_one hK
  refine ⟨(1 + K) * Real.sqrt M, mul_nonneg hK' (Real.sqrt_nonneg _), ?_⟩
  intro t ht
  have hsquare : q.potential (k + 2) (ψ t) l ^ 2 ≤ M * Real.exp (-δ₀ * (t - s)) := by
    apply (hi _ ht).trans
    have hprod := mul_le_mul (hzero t ht) (hb t ht) (q.potential_nonneg _ _ _)
      (mul_nonneg hC₀ (Real.exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left hprod hI).trans_eq
    dsimp [M]
    ring
  unfold Errors.total
  apply (add_le_add le_rfl (hk _ ht)).trans
  rw [← one_add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (half_rate_of_sq hM hsquare) hK'

/-- Interpolate before undoing the chosen fixed pullback. -/
theorem RateInputs.tail_rate (a : RateInputs G q φ) {ψ : ℝ → H} {s : ℝ} {l : H}
    (h : StableTail q ψ l s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, s ≤ t →
      q.total k (ψ t) l ≤ C * Real.exp (-δ * (t - s)) := by
  apply tail_rate_of_interpolation _ _ h
  · intro k
    obtain ⟨I, hi, comp⟩ := a.interpolate k
    exact ⟨I, hi, fun t _ => comp _ _⟩
  · intro k
    obtain ⟨K, hk, comp⟩ := a.metric_control k
    exact ⟨K, hk, fun t _ => comp _ _⟩

/-- The automorphism and the starting time are both fixed once. Returning
to original coordinates changes only the constants in Theorem 6.6. -/
theorem RateInputs.pullback (a : RateInputs G q φ) (g : G) {s : ℝ} (hs : 0 ≤ s)
    {l : H} (h : StableTail q (fun t => g • φ t) l s) :
    Exponential q φ (g⁻¹ • l) := by
  obtain ⟨δ, hδ, htail⟩ := a.tail_rate h
  refine ⟨δ, hδ, ?_⟩
  intro k
  obtain ⟨C, _, hC⟩ := htail k
  obtain ⟨K, hK, hk⟩ := a.fixed g⁻¹ k
  obtain ⟨B, hB, hb⟩ := a.bounded (g⁻¹ • l) k s hs
  apply extend_rate (C := K * C) hδ hB hb
  intro t ht
  have hcomp := hk (g • φ t) l
  rw [inv_smul_smul] at hcomp
  rw [mul_assoc]
  exact hcomp.trans (mul_le_mul_of_nonneg_left (hC t ht) hK)

end PCF.Flow
