module

public import Kahler.TerminalPairing
public import Kahler.DiscountedPairing
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Splitting the shifted inverse at a finite time

The heat path starts at an order-determining test. Its values at
positive times lie in the domain of the generator. Neither a spectral
representation nor differentiability of the shifted solution is used.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
local notation "H" => Lp ℝ 2 μ

/-- J embeds test functions, L is the generator in the same L² space. -/
structure HeatTest (J L : E → H) (k : H) (r : ℝ) (u : ℝ → H) : Prop where
  initial : u 0 = k
  cont : ContinuousOn u (Icc 0 r)
  pos : ∀ s ∈ Icc 0 r, 0 ≤ u s
  mass : ∀ s ∈ Icc 0 r, (∫ x, u s x ∂μ) = ∫ x, k x ∂μ
  deriv : ∀ s ∈ Ioo 0 r, ∃ ξ, J ξ = u s ∧ HasDerivAt u (L ξ) s

variable {J L : E → Lp ℝ 2 μ} {h v k : Lp ℝ 2 μ} {t ε r M I D : ℝ} {u : ℝ → Lp ℝ 2 μ}

theorem HeatTest.pairing_deriv (test : HeatTest (μ := μ) J L k r u) (ht : 0 < t)
    (eq : ∀ ξ, ⟪J ξ - t • L ξ,v⟫ = ⟪J ξ,h⟫) (s : ℝ) (hs : s ∈ Ioo 0 r) :
    HasDerivAt (fun y => ⟪u y,t • v⟫) (t⁻¹ * ⟪u s,t • v⟫ - ⟪u s,h⟫) s := by
  obtain ⟨ξ,hξ,d⟩ := test.deriv s hs
  apply (d.inner ℝ (hasDerivAt_const s (t • v))).congr_deriv
  rw [inner_zero_right,zero_add,← hξ,← eq,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    inv_mul_cancel_left₀ ht.ne',sub_sub_cancel]

/-- Finite-interval form of Tian–Zheng (5.43b). D controls the terminal
L² norm, I the time integral of its pairing with h after ε.
The coefficient D does not occur in the resulting inequality. -/
theorem heat_shift_split [IsFiniteMeasure μ] {P : H → Prop} {one : H}
    (detect : ∀ y : H, (∀ k, P k → 0 ≤ ⟪k,y⟫) → 0 ≤ y)
    (unit : ∀ᵐ x ∂μ, one x = 1) (pos : ∀ k, P k → 0 ≤ k)
    (ht : 0 < t) (ht₁ : t ≤ 1) (he : 0 < ε) (le : ε ≤ r)
    (hn : 0 ≤ h) (hm : 0 ≤ M) (size : ∀ᵐ x ∂μ, |h x| ≤ M) (hi : 0 ≤ I)
    (eq : ∀ ξ, ⟪J ξ - t • L ξ,v⟫ = ⟪J ξ,h⟫)
    (paths : ∀ k, P k → ∃ u : ℝ → H, HeatTest (μ := μ) J L k r u ∧
      ‖u r‖ ≤ D * (∫ y, k y ∂μ) ∧
      (∫ s in ε..r, ⟪u s,h⟫) ≤ I * (∫ y, k y ∂μ)) :
    ∃ Z : ℝ, 0 ≤ Z ∧ eLpNorm (⇑(t • v)) ∞ μ = ENNReal.ofReal Z ∧
      (1 - Real.exp (-r)) * Z ≤ ε * M + I := by
  apply l2_sup_absorb (D := D) detect unit pos (add_nonneg (mul_nonneg he.le hm) hi)
    (Real.exp_pos _).le
  intro k hk
  obtain ⟨u,test,last,late⟩ := paths k hk
  have mem := right_mem_Icc.mpr (he.le.trans le)
  refine ⟨u r,test.pos _ mem,test.mass _ mem,last,?_⟩
  have early (s : ℝ) (hs : s ∈ Icc 0 ε) : ⟪u s,h⟫ ≤ M * (∫ x, k x ∂μ) := by
    have hs' := Icc_subset_Icc_right le hs
    rw [← test.mass s hs']
    exact (le_abs_self _).trans (abs_pairing_le_mass (test.pos s hs') size)
  have bound := discounted_pairing_split ht ht₁ he le
    (test.cont.inner continuousOn_const) (test.cont.inner continuousOn_const)
    (test.pairing_deriv ht eq)
    (fun s hs => (l2_nonneg_iff_inner_nonneg h).mp hn _ (test.pos s hs)) early late
  rw [test.initial,← mul_assoc,← add_mul] at bound
  exact bound

/-- For a path with an inverse-time smoothing bound the late term
is controlled by the mass of the source, including its sign changes. -/
theorem HeatTest.late_le_log [IsFiniteMeasure μ]
    (test : HeatTest (μ := μ) J L k r u) (he : 0 < ε) (le : ε ≤ r)
    (cap : ∀ s ∈ Icc ε r, ∀ᵐ x ∂μ, u s x ≤ D / s * (∫ y, k y ∂μ)) :
    (∫ s in ε..r, ⟪u s,h⟫) ≤
      D * (∫ x, |h x| ∂μ) * Real.log (r / ε) * (∫ y, k y ∂μ) := by
  rw [mul_right_comm _ (Real.log _)]
  apply time_integral_le_log he le
    ((test.cont.mono (Icc_subset_Icc_left he.le)).inner continuousOn_const)
  intro s hs
  have nn := test.pos s (Icc_subset_Icc_left he.le hs)
  refine (le_abs_self _).trans ((abs_pairing_le_of_test_bound nn (cap s hs)).trans_eq ?_)
  rw [div_eq_mul_inv]
  ac_rfl

end Kahler
