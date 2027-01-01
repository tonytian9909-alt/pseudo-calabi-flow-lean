module

public import Kahler.FormFamily
import Kahler.SimultaneousFrame
import Kahler.Moment

/-! # Bounds for contraction against a continuous Hermitian metric

The normalizing frame is chosen at a single point. No derivatives of
the metric or smooth local potential are used. The volume in the
integral estimate can be any finite measure.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MatrixCalculus MeasureTheory
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (hp : G.Positive)

include hp

/-- Pairing with the metric gives the relative trace. -/
theorem Positive.pair_self (D : a.Form) (x : M) :
    G.pair G D x = relativeReal (G.coeff (a.index x) (a.point x))
      (D.coeff (a.index x) (a.point x)) := by
  rw [pair, relativePair, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (hp _ _ (a.point_mem x)).det_pos.ne'), one_mul, relativeReal]

theorem Positive.pair_nonneg (D : a.Form) (x : M) : 0 ≤ G.pair D D x := by
  obtain ⟨_,ha,hg⟩ := normalizing_frame (hp _ _ (a.point_mem x))
  exact relativePair_nonneg ha hg.symm (D.herm _ _ (a.point_mem x))

theorem Positive.pair_sq_le (T H : a.Form) (x : M) :
    G.pair T H x ^ 2 ≤ G.pair T T x * G.pair H H x := by
  obtain ⟨_,ha,hg⟩ := normalizing_frame (hp _ _ (a.point_mem x))
  exact relativePair_sq_le ha hg.symm (T.herm _ _ (a.point_mem x)) (H.herm _ _ (a.point_mem x))

theorem Positive.abs_pair_le (T H : a.Form) (x : M) :
    |G.pair T H x| ≤ Real.sqrt (G.pair T T x) * Real.sqrt (G.pair H H x) := by
  rw [← Real.sqrt_mul (hp.pair_nonneg T x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hp.pair_sq_le T H x)

variable [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

theorem Positive.integral_pair_rpow_le (T H : a.Form) (μ : Measure M) [IsFiniteMeasure μ]
    {q C : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ C) (h : ∀ x, G.pair T T x ≤ C^2) :
    (∫ x, |G.pair T H x| ^ q ∂μ) ≤
      C ^ q * ∫ x, Real.sqrt (G.pair H H x) ^ q ∂μ := by
  have bound (x : M) : |G.pair T H x| ≤ C * Real.sqrt (G.pair H H x) :=
    (hp.abs_pair_le T H x).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hc, h x⟩) (Real.sqrt_nonneg _))
  have hq' := moment_mono (μ := μ) hq (hp.continuous_pair T H).abs
    (continuous_const.mul (hp.continuous_pair H H).sqrt) (fun x => abs_nonneg _) bound
  simpa only [moment, Pi.mul_apply, Real.mul_rpow hc (Real.sqrt_nonneg _),
    integral_const_mul] using hq'

end Kahler.ComplexCover.Form
