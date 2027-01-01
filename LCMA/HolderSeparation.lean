module

public import LCMA.HolderDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separation by local Hölder tests

A truncated power of the distance detects a strict inequality of
continuous densities. Only full support of the measure is needed.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Probe
variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
    {μ : Measure X} [IsProbabilityMeasure μ] {γ K : ℝ}
local notation "H" => Lp ℝ 2 μ
local notation "J" => ContinuousMap.toLp 2 μ ℝ
local notation "Q" => SmoothProbability a μ

theorem expect_eq (q : Q) (v : C(X,ℝ)) : expect q v = ∫ x, v x * q.val x ∂μ := by
  change q.avg (J v) = _
  rw [SmoothProbability.avg_eq]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ v] with x e
  rw [e]

theorem dual_self (γ : ℝ) (q : Q) : dual γ q q = 0 := by
  have : Nonempty {v : C(X,ℝ) // HolderBound γ 1 v} :=
    ⟨⟨0,fun x y => by simpa using Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) γ⟩⟩
  simp [dual]

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
private theorem radius_diff (x y z : X) (hp : 0 < γ) (hl : γ ≤ 1) :
    |radius x hp y - radius x hp z| ≤ dist y z ^ γ := by
  have one (u v : X) : radius x hp u - radius x hp v ≤ dist u v ^ γ := by
    rw [sub_le_iff_le_add]
    change dist x u ^ γ ≤ dist u v ^ γ + dist x v ^ γ
    rw [dist_comm x u,dist_comm x v]
    exact radius_triangle u v x hp hl
  exact abs_sub_le_iff.mpr ⟨one y z,by rw [dist_comm]; exact one z y⟩

variable [Measure.IsOpenPosMeasure μ]
theorem dual_pos (hp : 0 < γ) (hl : γ ≤ 1) {q r : Q} {x : X}
    (h : r.val x < q.val x) : 0 < dual γ q r := by
  obtain ⟨δ,hd,ball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt r.val.continuous q.val.continuous) x h
  let v : C(X,ℝ) := ⟨fun y => max (δ ^ γ - radius x hp y) 0,
    (continuous_const.sub (radius x hp).continuous).max continuous_const⟩
  have hold : HolderBound γ 1 v := by
    intro y z
    rw [one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact radius_diff x y z hp hl
    · rw [sub_self,abs_zero]
      exact Real.rpow_nonneg dist_nonneg _
  have nn (y : X) : 0 ≤ v y * q.val y - v y * r.val y := by
    rw [← mul_sub]
    by_cases low : dist x y < δ
    · have gt : r.val y < q.val y := ball (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt low))
      exact mul_nonneg (le_max_right _ _) (sub_nonneg.mpr gt.le)
    have z : v y = 0 :=
      max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow hd.le (le_of_not_gt low) hp.le))
    rw [z,zero_mul]
  have pos : 0 < v x := by
    change 0 < max (δ ^ γ - dist x x ^ γ) 0
    rw [dist_self,Real.zero_rpow hp.ne',sub_zero]
    exact lt_max_of_lt_left (Real.rpow_pos_of_pos hd _)
  have integrable (s : Q) : Integrable (fun y => v y * s.val y) μ :=
    (v.continuous.mul s.val.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have strict : 0 < expect q v - expect r v := by
    rw [expect_eq,expect_eq,← integral_sub (integrable q) (integrable r)]
    apply integral_pos_of_integrable_nonneg_ne_zero (x := x)
      ((v.continuous.mul q.val.continuous).sub (v.continuous.mul r.val.continuous))
      ((integrable q).sub (integrable r)) nn
    exact (sub_pos.mpr (mul_lt_mul_of_pos_left h pos)).ne'
  exact (strict.trans_le (le_abs_self _)).trans_le (test_le hp q r hold)

theorem dual_eq_zero (hp : 0 < γ) (hl : γ ≤ 1) (q r : Q) :
    dual γ q r = 0 ↔ q = r := by
  refine ⟨fun h => ?_,by rintro rfl; exact dual_self _ _⟩
  apply SmoothProbability.ext
  ext x
  rcases lt_trichotomy (q.val x) (r.val x) with lt|eq|gt
  · rw [dual_comm] at h
    exact False.elim ((dual_pos hp hl lt).ne' h)
  · exact eq
  · exact False.elim ((dual_pos hp hl gt).ne' h)

end Probe
end LCMA
