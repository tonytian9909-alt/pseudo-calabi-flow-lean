module

public import Kahler.DualEnergy
public import Kahler.LocalDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Moving a dual estimate back to the original metric

The pairing sees the source in the reference volume. A positive
fraction of the initial square norm suffices, without orthogonality.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b u k : a.Potential} {z f ψ : X → ℝ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {s D B : ℝ}

private theorem absorb_square {Z P L E : ℝ} (hz : 0 ≤ Z) (hl : Z ≤ 2 * P)
    (sq : P ^ 2 ≤ L * Z * E) (pos : 0 ≤ L * E) : Z ≤ 4 * L * E := by
  rcases hz.eq_or_lt with h|h
  · rw [← h, mul_assoc]
    exact mul_nonneg (by norm_num) pos
  apply le_of_mul_le_mul_right _ h
  linarith only [pow_le_pow_left₀ hz hl 2,sq]

theorem GreenComparison.support_bound (cmp : k.GreenComparison u ν (b.probability ν) (D*s))
    (w : a.Partition) (hk : b.Represents k ψ) (hs : 0 < s) (hd : 0 ≤ D)
    (hB : ∀ x, |b.ratio k x| ≤ B)
    (hz : a.Twice z) (hf : Continuous f) (zero : (∫ x, f x ∂b.probability ν) = 0)
    (dual : k.DualBound ν (b.probability ν) f (s * ∫ x, z x ^ 2 ∂k.probability ν))
    (square : (∫ x, f x ^ 2 ∂b.probability ν) ≤ 4 * Real.exp B * ∫ x, z x ^ 2 ∂k.probability ν)
    (lower : (∫ x, z x ^ 2 ∂k.probability ν) ≤ 2 * ∫ x, f x * z x ∂b.probability ν) :
    (∫ x, z x ^ 2 ∂b.probability ν) ≤
      4 * Real.exp B * (1 + D * (4 * Real.exp B)) *
        (s * ∫ x, (u.length z x)^2 ∂u.probability ν) := by
  let Z := ∫ x, z x ^ 2 ∂k.probability ν
  let L := (1 + D * (4 * Real.exp B)) * s
  have energy := u.dirichlet_nonneg ν z
  have up : s * Z + D*s * (∫ x, f x ^ 2 ∂b.probability ν) ≤ L * Z :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left square (mul_nonneg hd hs.le))).trans_eq
      (by unfold L Z; ring)
  have sq := ((cmp f hf zero _ dual).sq_le w hz).trans (mul_le_mul_of_nonneg_right up energy)
  have est := absorb_square (integral_nonneg fun _ => sq_nonneg _) lower sq
    (mul_nonneg (show 0 ≤ L by unfold L; positivity) energy)
  have mass := setIntegral_exp_density_le (b.continuous_ratio k).neg
    (exp_density_inv (b.continuous_ratio k) (hk.probability_ratio w ν))
    MeasurableSet.univ (fun x _ => (neg_le_abs _).trans (hB x))
    (show Continuous (fun x => z x ^ 2) from (a.continuous_test hz).pow 2) (fun _ _ => sq_nonneg _)
  rw [setIntegral_univ, setIntegral_univ] at mass
  refine (mass.trans (mul_le_mul_of_nonneg_left est (Real.exp_pos _).le)).trans_eq ?_
  simp only [length_energy, dirichlet, L]
  ring

end Kahler.ComplexCover.Potential
