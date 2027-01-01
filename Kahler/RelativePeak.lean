module

public import Kahler.RelativeMaximum
import Kahler.CoverShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Local mass forced by a normalized peak

Only a one-sided bound on the test and a lower bound on its operator
are used. The barrier's height at the pole must account for the local
amplitude M, even though its required operator bound stays fixed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X}
  {g : a.Potential} {μ : Measure X} [IsFiniteMeasure μ] {ρ : X → ℝ}
  {B : Set X} {r β δ C θ M : ℝ} {v G : X → ℝ} {q : X}

/-- A quantitative superlevel estimate for a signed peak. This is
the relative maximum step of Tian–Zheng (5.39), normalized to the
source size 5/4 used in the level-set iteration. -/
theorem RelativeMaximum.peak (test : g.RelativeMaximum μ ρ B r δ C θ)
    (hB : 0 < μ.real B) (hb : β ≤ δ) (hc : 0 ≤ C) (ht : 0 < θ)
    (hm : 0 < M) (small : C * β ^ θ < 1 / (4*M)) (hq : q ∈ B)
    (hg : a.Twice G) (center : G q ≤ 1 / (4*M))
    (inside : closure (B ∩ {y | G y < 1}) ⊆ B)
    (barrier : ∀ y ∈ B, 0 ≤ G y ∧ r * (ρ y * g.laplacian G y) ≤ 1/4)
    (hv : a.Twice v) (peak : 1 ≤ v q)
    (bound : ∀ y ∈ B, v y ≤ M ∧ -M ≤ r * (ρ y * g.laplacian v y)) :
    β * μ.real B ≤ μ.real {y | 1/2 ≤ v y} := by
  let z := fun y => M⁻¹ * v y + -1 * G y
  let w := fun y => z y - M⁻¹ * (1/2)
  have hz : a.Twice z := hv.linear hg _ _
  have hw : a.Twice w := fun i => (hz i).sub contDiffOn_const
  have key := inv_mul_cancel₀ hm.ne'
  have val : 1 / (4*M) ≤ w q := by
    rw [show 1 / (4*M) = M⁻¹ / 4 by field_simp] at center ⊢
    unfold w z
    linarith only [center,mul_le_mul_of_nonneg_left peak (inv_pos.mpr hm).le]
  have side (y) (hy : y ∈ B) (h : 0 < w y) : G y < 1 ∧ 1/2 ≤ v y := by
    unfold w z at h
    constructor
    · linarith only [h,key,inv_pos.mpr hm,
        mul_le_mul_of_nonneg_left (bound y hy).1 (inv_pos.mpr hm).le]
    · apply le_of_mul_le_mul_left _ (inv_pos.mpr hm)
      linarith only [h,(barrier y hy).1]
  have supp : closure (B ∩ {y | 0 < w y}) ⊆ B := by
    apply Subset.trans (closure_mono _) inside
    exact fun y hy => ⟨hy.1,(side y hy.1 hy.2).1⟩
  have sub : B ∩ {y | 0 < w y} ⊆ {y | 1/2 ≤ v y} :=
    fun y hy => (side y hy.1 hy.2).2
  have lap (y) (hy : y ∈ B) (_ : 0 < w y) : -(5/4) ≤ r * (ρ y * g.laplacian w y) := by
    rw [show g.laplacian w = g.laplacian z from g.laplacian_sub_const _ z]
    unfold z
    rw [g.laplacian_linear hv hg]
    linarith only [key,mul_le_mul_of_nonneg_left (bound y hy).2 (inv_pos.mpr hm).le,
      (barrier y hy).2]
  refine le_trans ?_ (measureReal_mono sub)
  by_contra! fail
  have low := (div_lt_iff₀ hB).mpr fail
  exact small.not_ge (val.trans ((test w hw supp lap (low.le.trans hb) q hq).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg measureReal_nonneg hB.le) low.le ht.le) hc)))

end Kahler.ComplexCover.Potential
