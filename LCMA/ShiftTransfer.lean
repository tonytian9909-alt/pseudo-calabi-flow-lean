module

public import LCMA.ResolventPair
import Kahler.LocalPositiveTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From a single scale to all weak shifts

A bound on Rᵣh is inherited by t Rₜh for all 0 < t ≤ 1 and 0 < r ≤ 1.
For smaller times use positivity. For larger times Rₜh is a convex
combination of Rᵣh and RₜRᵣh. No heat kernel or essential boundedness
of the shifted solution is assumed.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) {t r C : ℝ}

local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 μ
local notation "J" => ContinuousMap.toLp 2 μ ℝ
local notation "R" => l2Resolvent w ν p

private theorem scaled_le_of_one_scale {h : H} (nn : 0 ≤ h)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    (cap : R hr h ≤ J (ContinuousMap.const X C)) :
    t • R ht h ≤ J (ContinuousMap.const X C) := by
  let U : H := J (ContinuousMap.const X C)
  have hu : 0 ≤ U := (l2Resolvent_nonneg w ν p hr nn).trans cap
  rcases le_total t r with tr|rt
  · have pair := l2Resolvent_pair w ν p hr ht tr
    let := pair.ordered
    have order : t • R ht h ≤ r • R hr h := by
      rw [← sub_nonneg,pair.identity]
      exact smul_nonneg (sub_nonneg.mpr tr)
        (l2Resolvent_nonneg w ν p hr (l2Resolvent_nonneg w ν p ht nn))
    exact order.trans ((smul_le_smul_of_nonneg_left cap hr.le).trans
      (smul_le_of_le_one_left hu hr₁))
  · have pair := l2Resolvent_pair w ν p ht hr rt
    let := pair.ordered
    have le := l2Resolvent_mono w ν p ht cap
    rw [l2Resolvent_const] at le
    calc
      _ = (t-r) • R ht (R hr h) + r • R hr h := (sub_eq_iff_eq_add.mp (pair.identity h))
      _ ≤ (t-r) • U + r • U := add_le_add
        (smul_le_smul_of_nonneg_left le (sub_nonneg.mpr rt))
        (smul_le_smul_of_nonneg_left cap hr.le)
      _ ≤ U := by rw [← add_smul,sub_add_cancel]; exact smul_le_of_le_one_left hu ht₁

/-- A single local pairing estimate, on fourth-order nonnegative
tests of mass one, controls all shifts of a nonnegative L² source.
The neighborhood cover may depend on the source. -/
theorem WeakApprox.sup_of_local_resolvent {h v : H} (sol : WeakApprox ν g t h v)
    (nn : 0 ≤ h) (ht : 0 < t) (ht₁ : t ≤ 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    {U : X → Set X} (nbhd : ∀ x, U x ∈ 𝓝 x)
    (bound : ∀ φ : a.Test4, (∀ x, 0 ≤ φ.val x) → (∫ x, φ.val x ∂μ) = 1 →
      (∃ x, tsupport φ.val ⊆ U x) →
      (∫ x, h x * (continuousResolvent w ν p hr (a.test4ToContinuousMap φ)) x ∂μ) ≤ C) :
    eLpNorm (⇑(t • v)) ∞ μ ≤ ENNReal.ofReal C := by
  have cap : R hr h ≤ J (ContinuousMap.const X C) := by
    apply sub_nonneg.mp
    apply a.l2_nonneg_of_local_test4 μ nbhd
    intro φ pos mass supp
    have swap (x : H) : ⟪R hr x,h⟫ = ⟪x,R hr h⟫ :=
      (l2Resolvent_selfAdjoint w ν p hr).isSymmetric x h
    rw [inner_sub_right,sub_nonneg,← swap]
    change ⟪R hr (J (a.test4ToContinuousMap φ)),h⟫ ≤ _
    rw [continuousResolvent_toLp,L2.inner_def,L2.inner_def]
    refine le_trans (le_trans (le_of_eq ?_) (bound φ pos mass supp)) (le_of_eq ?_)
    · apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        (continuousResolvent w ν p hr (a.test4ToContinuousMap φ))] with x hx
      rw [Real.inner_apply,hx,mul_comm]
    · calc
        _ = ∫ x, C * φ.val x ∂μ := by rw [integral_const_mul,mass,mul_one]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [a.coeFn_test4ToLp μ 2 φ,
            ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X C)] with x hx hy
          rw [Real.inner_apply,hx,hy]
          exact mul_comm _ _
  rw [(weakApprox_iff_eq w ν p ht).mp sol]
  have high := scaled_le_of_one_scale w ν p nn ht ht₁ hr hr₁ cap
  have low := l2Resolvent_nonneg w ν p ht nn
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [(Lp.coeFn_le _ _).mpr high,(Lp.coeFn_nonneg _).mpr low,
    Lp.coeFn_smul t (R ht h),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X C)] with x hi lo sm cn
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (t • R ht h) x by
    rw [sm,Pi.smul_apply,smul_eq_mul]; exact mul_nonneg ht.le lo)]
  exact hi.trans_eq cn

end LCMA
