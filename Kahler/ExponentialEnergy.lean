module

public import Kahler.ExponentialIntegrability

/-! # Logarithmic exponential estimates on energy sublevels

The input is Di Nezza–Guedj–Lu, [Finite entropy vs finite energy,
Corollary 2.2](https://arxiv.org/pdf/2006.07061#page=8) at p = 1,
restricted to the continuous potentials used in the envelope argument.
-/
@[expose] public section
namespace Kahler
open Set

variable {X : Type*} [TopologicalSpace X]

/-- On a fixed background of volume one, ν integrates against ωⁿ and
E u is the integral of −u against (ω + ddᶜu)ⁿ. Both constants are fixed
before choosing the positive integer exponent and the potential. -/
def ExponentialEnergy (n : ℕ) (ν : (X → ℝ) → ℝ) (psh : (X → ℝ) → Prop)
    (E : (X → ℝ) → ℝ) : Prop :=
  ν (fun _ => 1) = 1 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ k : ℕ, 0 < k → ∀ u, psh u → Continuous u → IsGreatest (range u) (-1) →
      Real.log (ν (fun x => Real.exp (-(k : ℝ) * u x))) ≤
        A * (k : ℝ) ^ (1 + n) * E u + B

variable {n : ℕ} {ν E : (X → ℝ) → ℝ} {psh : (X → ℝ) → Prop}

/-- The same constants work on every energy sublevel. The inequality
`Real.le_exp_log` also covers a nonpositive value of an abstract ν. -/
theorem ExponentialEnergy.sublevels (h : ExponentialEnergy n ν psh E)
    (unit : ν (fun _ => 1) = 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ L : ℝ,
      ∀ u, psh u → Continuous u → IsGreatest (range u) (-1) → E u ≤ L →
        ν (fun x => Real.exp (-(k : ℝ) * u x)) ≤ Real.exp (A * (k : ℝ) ^ (1 + n) * L + B) := by
  obtain ⟨A,B,hA,hB,bound⟩ := h unit
  refine ⟨A,B,hA,hB,fun k hk L u hu cont top he => ?_⟩
  refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr
    ((bound k hk u hu cont top).trans ?_))
  exact add_le_add_left (mul_le_mul_of_nonneg_left he
    (mul_nonneg hA.le (pow_nonneg (Nat.cast_nonneg _) _))) _

theorem ExponentialEnergy.moserTrudinger (h : ExponentialEnergy n ν psh E) :
    MoserTrudinger ν psh E := by
  intro unit k hk L _
  obtain ⟨A,B,_,_,bound⟩ := h.sublevels unit
  exact ⟨Real.exp (A * (k : ℝ) ^ (1 + n) * L + B), bound k hk L⟩

end Kahler
