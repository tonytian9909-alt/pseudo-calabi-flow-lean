module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Jensen and entropy duality

The averaging functional μ only has to preserve linear inequalities on the
admissible integrands D. For example, D can mean integrability for a measure,
or continuity on a compact space. No topology or geometry on X is required.
Weights in Jensen may vanish and their total mass need not be one.
-/

@[expose] public section
namespace PCF.Estimates

variable {X : Type*}

/-- Order and linearity restricted to the class D on which μ is used. -/
abbrev MeanComparison (μ : (X → ℝ) → ℝ) (D : (X → ℝ) → Prop) : Prop :=
  ∀ (f g k : X → ℝ) (a b c : ℝ), D f → D g → D k →
    (∀ x, a * f x + b * g x ≤ c * k x) → a * μ f + b * μ g ≤ c * μ k

variable {μ : (X → ℝ) → ℝ} {D : (X → ℝ) → Prop}
variable (cmp : MeanComparison μ D)
include cmp

/-- The tangent inequality exp(F) − 1 ≤ exp(F) F gives nonnegative entropy
whenever the new mass is at least the reference mass. -/
theorem entropy_nonneg {F : X → ℝ} (hρ : D (fun x => Real.exp (F x)))
    (h1 : D (fun _ => 1)) (hent : D (fun x => Real.exp (F x) * F x))
    (mass : μ (fun _ => 1) ≤ μ (fun x => Real.exp (F x))) :
    0 ≤ μ (fun x => Real.exp (F x) * F x) := by
  have hi := cmp _ _ _ 1 (-1) 1 hρ h1 hent (by
    intro x
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-F x))
      (Real.exp_pos (F x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
    linarith only [ht])
  linarith only [hi, mass]

/-- Exponential Jensen for a nonnegative weight of positive finite mass.
The scalar θ may have either sign. -/
theorem weighted_exp_jensen {w v : X → ℝ} (θ : ℝ) (hw : D w)
    (hv : D (fun x => w x * v x)) (he : D (fun x => w x * Real.exp (θ * v x)))
    (hn : ∀ x, 0 ≤ w x) (hp : 0 < μ w) :
    Real.exp (θ * (μ (fun x => w x * v x) / μ w)) * μ w ≤
      μ (fun x => w x * Real.exp (θ * v x)) := by
  let z := θ * (μ (fun x => w x * v x) / μ w)
  have hi := cmp _ _ _ (Real.exp z * (1 - z)) (Real.exp z * θ) 1 hw hv he (by
    intro x
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ * v x - z))
      (mul_nonneg (hn x) (Real.exp_pos z).le)
    rw [mul_assoc (w x) (Real.exp z) (Real.exp _), ← Real.exp_add,
      add_sub_cancel] at ht
    linarith only [ht])
  have hz : z * μ w = θ * μ (fun x => w x * v x) := by
    unfold z
    rw [mul_assoc, div_mul_cancel₀ _ hp.ne']
  change Real.exp z * μ w ≤ _
  linarith only [hi, congrArg (fun r => Real.exp z * r) hz]

/-- A bound on the exponential moment controls the tilted average.
Positivity of L follows from the other hypotheses. -/
theorem weighted_jensen {w v : X → ℝ} {θ L : ℝ} (hw : D w)
    (hv : D (fun x => w x * v x)) (he : D (fun x => w x * Real.exp (θ * v x)))
    (hn : ∀ x, 0 ≤ w x) (hp : 0 < μ w)
    (hL : μ (fun x => w x * Real.exp (θ * v x)) ≤ L) :
    θ * (μ (fun x => w x * v x) / μ w) ≤ Real.log L - Real.log (μ w) := by
  have hi := weighted_exp_jensen cmp θ hw hv he hn hp
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hp) (hi.trans hL)
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hlog
  exact le_sub_iff_add_le.mpr hlog

/-- Entropy duality for a log density F of unit mass. An exponential
moment bound exp(B) on θ f costs B beyond the relative entropy.
This is Jensen with weight exp(F) applied to θ f − F. -/
theorem entropy_dual {F f : X → ℝ} {θ B : ℝ}
    (hρ : D (fun x => Real.exp (F x))) (hf : D (fun x => Real.exp (F x) * f x))
    (hent : D (fun x => Real.exp (F x) * F x))
    (hd : D (fun x => Real.exp (F x) * (θ * f x - F x)))
    (he : D (fun x => Real.exp (θ * f x))) (mass : μ (fun x => Real.exp (F x)) = 1)
    (hB : μ (fun x => Real.exp (θ * f x)) ≤ Real.exp B) :
    θ * μ (fun x => Real.exp (F x) * f x) ≤ μ (fun x => Real.exp (F x) * F x) + B := by
  have hi := cmp _ _ _ θ (-1) 1 hf hent hd (by intro x; exact le_of_eq (by ring))
  have cancel : (fun x => Real.exp (F x) * Real.exp (1 * (θ * f x - F x))) =
      (fun x => Real.exp (θ * f x)) := by
    funext x
    rw [one_mul, ← Real.exp_add, add_sub_cancel]
  have hj := weighted_jensen cmp (θ := 1) (v := fun x => θ * f x - F x)
    hρ hd (by rw [cancel]; exact he) (fun _ => (Real.exp_pos _).le)
    (mass.symm ▸ zero_lt_one) (L := Real.exp B) (by rw [cancel]; exact hB)
  rw [mass, div_one, one_mul, Real.log_exp, Real.log_one] at hj
  linarith only [hi, hj]

end PCF.Estimates
