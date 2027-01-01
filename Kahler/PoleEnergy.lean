module

public import Kahler.BackwardScale
public import Kahler.DyadicGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Normalization at the pole of a family of extremals

The mass I uses potential Φ − Φ(q), so the density at the pole is 1/I.
Here K is the square of the constant in (3.41). A time-dependent volume
floor affects the terminal depth but disappears from the output energy.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

def poleEnergy (P I V : ℝ) := P + Real.log I - Real.log V

variable {A D K P I J V W m : ℝ}

theorem poleEnergy_eq (hi : 0 < I) (hv : 0 < V) :
    Real.exp (P - poleEnergy P I V) = V * (1/I) := by
  rw [poleEnergy,show P - (P + Real.log I - Real.log V) = Real.log V - Real.log I by ring,
    Real.exp_sub,Real.exp_log hv,Real.exp_log hi,mul_one_div]

/-- Squared (3.41), nesting of balls and the negative exponential
moment give (3.43). The coefficient is strictly below 3/4 for 2A < D. -/
theorem poleEnergy_step (ha : 0 ≤ A) (hd : 0 < D) (hk : 0 < K)
    (hi : 0 < I) (hj : 0 < J) (hw : 0 < W) (nest : W ≤ V)
    (step : I^2 ≤ J * (K * W * Real.exp (A*m)))
    (mean : 1 + D * m ≤ poleEnergy P J W) :
    poleEnergy P I V ≤ (P + Real.log K)/2 +
      (1/2 + A/(2*D)) * poleEnergy P J W := by
  have bound := Real.log_le_log (pow_pos hi 2) step
  rw [Real.log_pow, Real.log_mul hj.ne' (by positivity), Real.log_mul (by positivity)
    (Real.exp_pos _).ne',Real.log_mul hk.ne' hw.ne',Real.log_exp] at bound
  have shift : A * m / 2 ≤ A/(2*D) * poleEnergy P J W := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left mean ha, ha]
  unfold poleEnergy at shift ⊢
  push_cast at bound
  linarith only [bound, Real.log_le_log hw nest, shift]

/-- An extension with bounded mass at exponent 1/2 supplies the
terminal estimate, uniformly in j. -/
theorem poleEnergy_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d : X → X → ℝ} {C H v : ℝ} (g : DyadicGrowth μ d A C)
    (ha : 0 ≤ A) (hc : 1 ≤ C) (hd : 2*A < D) (hk : 1 ≤ K)
    (hp : 0 ≤ P) (hv : 0 < v) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ q, v ≤ dyadicVolume μ d 0 q →
    ∀ I : ℕ → ℝ → ℝ,
      (∀ j b, 0 < b → b ≤ 1/2 → 0 < I j b) →
      (∀ j b, 0 < b → b ≤ 1/2 → ∃ m : ℝ,
        I j (b/2)^2 ≤ I (j+1) b *
          (K * dyadicVolume μ d (j+1) q * Real.exp (A*m)) ∧
        1 + D * m ≤ poleEnergy P (I (j+1) b) (dyadicVolume μ d (j+1) q)) →
      (∀ j, I j (1/2) ≤ H) →
      poleEnergy P (I 0 b) (dyadicVolume μ d 0 q) ≤
        1 + (P + Real.log K)/2 / (1 - (1/2 + A/(2*D))) := by
  let L := max (P + Real.log H - Real.log v) (Real.log C + A * Real.sqrt 2)
  have dp : 0 < D := by linarith
  have rate : 1/2 + A/(2*D) < 3/4 := by field_simp; linarith
  obtain ⟨j,_,it⟩ := backward_scale (L := L) (by positivity)
    (rate.trans (by norm_num)) (show 0 ≤ (P + Real.log K)/2 from
      div_nonneg (add_nonneg hp (Real.log_nonneg hk)) (by norm_num))
  refine ⟨(1/2)^(j+1), by positivity, ?_, fun q floor I pos step ext => ?_⟩
  · rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · apply it (fun l b => poleEnergy P (I l b) (dyadicVolume μ d l q))
    · intro l b hb half
      obtain ⟨m,s,t⟩ := step l b hb half
      exact poleEnergy_step ha dp (zero_lt_one.trans_le hk)
        (pos l _ (by positivity) (by linarith)) (pos _ _ hb half)
        (g.positive _ _) (dyadicVolume_succ _ _ _ _) s t
    · have key := g.log_floor (zero_lt_one.trans_le hc) j q
      have up := Real.log_le_log (pos j _ (by norm_num) le_rfl) (ext j)
      have slope : Real.log C + A * Real.sqrt 2 ≤ L := le_max_right _ _
      have base : P + Real.log H - Real.log v ≤ L := le_max_left _ _
      unfold poleEnergy
      linarith only [key,up,base,Real.log_le_log hv floor,
        mul_le_mul_of_nonneg_left slope (Nat.cast_nonneg j)]

end Kahler
