module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two expressions for the tilted density in Tian–Zheng §6.2

Choose A on the background before p. The coefficient of the potential
in G depends on p, while the contraction rate in (6.15) is always A.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow

def momentSlope (A p : ℝ) : ℝ := p * A / (p - 1)

def momentExponent (A p F u : ℝ) : ℝ := p * (F - A * u)

theorem momentSlope_mul {p : ℝ} (hp : 1 < p) (A : ℝ) :
    momentSlope A p * (p - 1) = p * A :=
  div_mul_cancel₀ _ (sub_pos.mpr hp).ne'

theorem momentSlope_gt {A p : ℝ} (hA : 0 < A) (hp : 1 < p) : A < momentSlope A p := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith only [hA]

theorem momentExponent_eq {p : ℝ} (hp : 1 < p) (A F u : ℝ) :
    momentExponent A p F u = F + (p - 1) * (F - momentSlope A p * u) := by
  unfold momentExponent
  rw [mul_sub (p - 1), ← mul_assoc (p - 1), mul_comm (p - 1) (momentSlope A p),
    momentSlope_mul hp]
  ring

end PCF.Flow
