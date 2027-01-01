module

public import Kahler.LogAverage
public import Kahler.HessianTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large sublevel sets of local Hessian barriers

The normalization uses a center value and a weighted trace bound.
The latter costs the complex dimension even when the Hessian bound
itself is independent of dimension.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {g : a.Potential} {ρ v : X → ℝ} {D B I : Set X}
  {r U L K b C : ℝ}

/-- Tian–Zheng (5.23), with L/r the bound relative to g and ρ the
multiplier in the generator. -/
theorem HessianUpperAt.affine_supersolution {x : X} (upper : g.HessianUpperAt v (L/r) x)
    (tv : a.Twice v) (hr : 0 < r) (hL : 0 ≤ L) (hk : 0 < K)
    (rho : ρ x ∈ Icc (0:ℝ) U) (budget : U * L * Fintype.card ι ≤ K) :
    r * (ρ x * g.laplacian (fun y => 1 + v y / K) x) ≤ 1 := by
  have tw : a.Twice (fun y => 1 + v y / K) :=
    fun i => contDiffOn_const.add ((tv i).div_const _)
  have affine := upper.tangent tv tw (inv_pos.mpr hk).le (Filter.Eventually.of_forall
    (fun y => le_of_eq (by ring)))
  have lap := affine.laplacian g
  rw [← frame_T_re,frame_T_self] at lap
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lap rho.1) hr.le).trans ?_
  rw [show r * (ρ x * (K⁻¹ * (L / r) * (Fintype.card ι:ℝ))) =
      ρ x * L * Fintype.card ι / K by field_simp,div_le_iff₀ hk,one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rho.2 hL)
    (Nat.cast_nonneg _)).trans budget

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The threshold is uniform over all barriers with the given Hessian
and center bounds. No information about v off D is used. -/
theorem LogTests.large_sublevel (test : g.LogTests μ ρ D B I r b C)
    (hb : 0 < b) (hc : 0 ≤ C) (subB : B ⊆ D) (tv : a.Twice v)
    (hr : 0 < r) (hL : 0 ≤ L) (hk : 0 < K)
    (rho : ∀ y ∈ D, ρ y ∈ Icc (0:ℝ) U) (budget : U * L * Fintype.card ι ≤ K)
    (upper : ∀ y ∈ D, 0 ≤ v y ∧ g.HessianUpperAt v (L/r) y)
    {x : X} (hx : x ∈ I) (center : v x ≤ K) {t : ℝ}
    (ht : 0 < t) (large : 8 * (Real.log 8 + C / b + C) ≤ t) :
    7/8 * μ.real B ≤ μ.real (B ∩ {y | v y ≤ K * (Real.exp t - 1)}) := by
  let w (y : X) := 1 + v y / K
  have tw : a.Twice w := fun i => contDiffOn_const.add ((tv i).div_const _)
  have lo (y : X) (hy : y ∈ D) : 1 ≤ w y :=
    le_add_of_nonneg_right (div_nonneg (upper y hy).1 hk.le)
  have op (y : X) (hy : y ∈ D) : r * (ρ y * g.laplacian w y) ≤ w y :=
    ((upper y hy).2.affine_supersolution tv hr hL hk (rho y hy) budget).trans (lo y hy)
  have small : w x ≤ 2 := by
    unfold w
    linarith only [(div_le_one hk).mpr center]
  have tail := (test.average_and_tail hb hc subB tw lo op hx small).2 t ht large
  have cover : B ⊆ (B ∩ {y | v y ≤ K * (Real.exp t - 1)}) ∪ (B ∩ {y | Real.exp t < w y}) := by
    intro y hy
    rcases le_or_gt (v y) (K * (Real.exp t - 1)) with h|h
    · exact Or.inl ⟨hy,h⟩
    refine Or.inr ⟨hy,?_⟩
    change Real.exp t < 1 + v y / K
    linarith only [(lt_div_iff₀' hk).mpr h]
  linarith only [tail, (measureReal_mono (μ := μ) cover).trans (measureReal_union_le _ _)]

end Kahler.ComplexCover.Potential
