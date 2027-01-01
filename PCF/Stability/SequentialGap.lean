module

public import PCF.Stability.StabilityGap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Spectral gap from compactness at zero energy

The normalized functions are not assumed orthogonal in the compactness
step. Only sequences of vanishing pure Hessian energy are needed. Their
limits can be smooth even if the entire unit slice is not compact among
smooth tests. The weakly compact version remains available as `Rayleigh.gap`.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability.Rayleigh
open Filter
open scoped Topology

variable {V Z : Type*} (a : Rayleigh V Z)

/-- This slice includes the kernel, so the compactness assertion also
applies to sequences of nonzero holomorphy potentials. -/
def centeredUnit (v : V) : Prop :=
  a.mean v = 0 ∧ a.grad v = 1 ∧ a.pure v ≤ 1

def CompactAtZero : Prop :=
  ∀ v : ℕ → V, (∀ j, a.centeredUnit (v j)) → Tendsto (a.pure ∘ v) atTop (𝓝 0) →
    ∃ u, a.centeredUnit u ∧ a.pure u = 0 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ z,
        Tendsto (fun j => a.pairing (v (σ j)) z) atTop (𝓝 (a.pairing u z))

structure Sequential : Prop where
  nonneg : ∀ v, 0 ≤ a.grad v ∧ 0 ≤ a.pure v
  normalize : ∀ v, a.admissible v → 0 < a.grad v →
    ∃ u, a.admissible u ∧ a.grad u = 1 ∧ a.pure u * a.grad v = a.pure v
  compact : a.CompactAtZero
  kernel : a.kernel

variable {a}

theorem Sequential.gap (s : a.Sequential) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, a.admissible v → c * a.grad v ≤ a.pure v := by
  by_contra! fail
  have bad (j : ℕ) : ∃ u, a.admissible u ∧ a.grad u = 1 ∧ a.pure u < 1 / ((j : ℝ) + 1) := by
    obtain ⟨v,hv,small⟩ := fail (1 / ((j : ℝ) + 1)) (by positivity)
    have pos : 0 < a.grad v := (s.nonneg v).1.lt_of_ne fun eq => by
      rw [← eq, mul_zero] at small
      exact small.not_ge (s.nonneg v).2
    obtain ⟨u,hu,unit,scale⟩ := s.normalize v hv pos
    exact ⟨u,hu,unit,lt_of_mul_lt_mul_right (scale.trans_lt small) pos.le⟩
  choose v hv one small using bad
  have norm (j : ℕ) : a.centeredUnit (v j) :=
    ⟨(hv j).1, one j, (small j).le.trans
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩
  have vanish : Tendsto (a.pure ∘ v) atTop (𝓝 0) :=
    squeeze_zero (fun j => (s.nonneg (v j)).2) (fun j => (small j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,hu,hzero,σ,_,lim⟩ := s.compact v norm vanish
  obtain ⟨z,hz⟩ := s.kernel u hu.1 hzero
  have h : a.pairing u z = 0 := tendsto_nhds_unique (lim z)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun j => ((hv (σ j)).2 z).symm)
  exact zero_ne_one (h.symm.trans (hz.trans hu.2.1))

end PCF.ParabolicTheory.Stability.Rayleigh
