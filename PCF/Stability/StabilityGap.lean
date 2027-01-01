module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # A uniform Rayleigh gap on the Futaki-orthogonal subspace

Chen–Zheng (8.6)–(8.10). The ambient space may include the metric as
well as the test function. Only the part of the weakly compact test set
with unit gradient and pure Hessian energy at most one is needed.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set

variable {V Z : Type*}

/-- For tests at varying metrics, `grad` and `pure` are the integrated
squares of the gradient and of the pure Hessian respectively. The index
can include all normalized weak limits, not just the smooth tests. -/
structure Rayleigh (V Z : Type*) where
  grad : V → ℝ
  pure : V → ℝ
  mean : V → ℝ
  pairing : V → Z → ℝ

namespace Rayleigh
variable (a : Rayleigh V Z)

/-- The mean constraint and the Futaki orthogonality conditions. -/
def admissible (v : V) : Prop := a.mean v = 0 ∧ ∀ z, a.pairing v z = 0

def unitSlice : Set V := {v | a.admissible v ∧ a.grad v = 1 ∧ a.pure v ≤ 1}

/-- Lichnerowicz kernel identification. Once ∂v is holomorphic,
one test direction pairs against the gradient of v itself. -/
def kernel : Prop := ∀ v, a.mean v = 0 → a.pure v = 0 →
  ∃ z : Z, a.pairing v z = a.grad v

theorem gap [TopologicalSpace V]
    (compact : IsCompact a.unitSlice) (lsc : LowerSemicontinuousOn a.pure a.unitSlice)
    (nonneg : ∀ v, 0 ≤ a.grad v ∧ 0 ≤ a.pure v)
    (normalize : ∀ v, a.admissible v → 0 < a.grad v →
      ∃ u, a.admissible u ∧ a.grad u = 1 ∧ a.pure u * a.grad v = a.pure v)
    (ker : a.kernel) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v, a.admissible v → lam * a.grad v ≤ a.pure v := by
  have unit : ∃ c : ℝ, 0 < c ∧ ∀ u, a.admissible u → a.grad u = 1 → c ≤ a.pure u := by
    by_cases ne : a.unitSlice.Nonempty
    · obtain ⟨x, hx, hmin⟩ := lsc.exists_isMinOn ne compact
      have hp : 0 < a.pure x := by
        refine lt_of_le_of_ne (nonneg x).2 fun eq => ?_
        obtain ⟨z, hz⟩ := ker x hx.1.1 eq.symm
        exact zero_ne_one ((hx.1.2 z).symm.trans (hz.trans hx.2.1))
      refine ⟨_, hp, ?_⟩
      intro u hu h₁
      rcases le_total (a.pure u) 1 with h | h
      · exact hmin ⟨hu, h₁, h⟩
      · exact hx.2.2.trans h
    · exact ⟨1, one_pos, fun u hu h₁ => le_of_not_gt fun h => ne ⟨u, hu, h₁, h.le⟩⟩
  obtain ⟨c, hc, h⟩ := unit
  refine ⟨c, hc, ?_⟩
  intro v hv
  rcases (nonneg v).1.eq_or_lt with h₀ | hp
  · rw [← h₀, mul_zero]
    exact (nonneg v).2
  obtain ⟨u, hu, h₁, he⟩ := normalize v hv hp
  exact (mul_le_mul_of_nonneg_right (h u hu h₁) hp.le).trans_eq he

/-- A bound on the Ricci form and the Ricci identity control the
mixed part on the normalized set before applying Rellich compactness. -/
theorem mixed_bound {C m l r : ℝ} {v : V} (hv : v ∈ a.unitSlice)
    (ricci : m = a.pure v + r) (hr : r ≤ C * a.grad v)
    {P : ℝ} (poincare : l ≤ P * a.grad v) :
    l + a.grad v + a.pure v + m ≤ P + 3 + C := by
  rw [hv.2.1, mul_one] at hr poincare
  linarith only [ricci, hr, poincare, hv.2.1, hv.2.2]

end Rayleigh
end PCF.ParabolicTheory.Stability
