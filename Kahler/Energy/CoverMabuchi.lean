module

public import Kahler.CoverRicciCocycle
public import Kahler.CoverShift
import Mathlib.Tactic.Ring

/-! # Mabuchi energy in a fixed Kähler class

The correction by the mean scalar curvature is kept until restriction
to an energy slice. This also gives a check on signs and normalization
by changing the additive constant in the potential.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def meanScalar (b : a.Potential) : ℝ :=
  ∫ x, (b.frame b x).traceRicci ∂b.probability ν

def relativeEntropy (b u : a.Potential) : ℝ :=
  ∫ x, Real.exp (b.ratio u x) * b.ratio u x ∂b.probability ν

def mabuchi (b u : a.Potential) (φ : M → ℝ) : ℝ :=
  b.relativeEntropy ν u - b.ricciPrimitive ν b u φ + b.meanScalar ν * b.aubinMabuchi ν u φ

omit [CompactSpace M] [Nonempty M] in
theorem entropy_sub_mabuchi (b u : a.Potential) (h : b.aubinMabuchi ν u φ = 0) :
    b.relativeEntropy ν u - b.mabuchi ν u φ = b.ricciPrimitive ν b u φ := by
  rw [mabuchi, h, mul_zero, add_zero, sub_sub_cancel]

omit [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] [Fintype κ] in
theorem ratio_segment_shift (u v : a.Potential) (k : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) (x : M) :
    u.ratio (u.segment (v.shift k) t) x = u.ratio (u.segment v t) x := by
  have hy := a.point_mem x
  rw [← a.point_eq x, u.ratio_log _ hy, u.ratio_log _ hy,
    u.segment_metric _ ht hy, u.segment_metric _ ht hy, v.shift_metric]

include w

theorem Represents.aubinMabuchi_shift (h : b.Represents u φ) (c : ℝ) :
    b.aubinMabuchi ν (u.shift c) (fun x => φ x - c) = b.aubinMabuchi ν u φ - c := by
  have e := h.aubinMabuchi_cocycle w ν (h.shift c)
  have d : (fun x => φ x - c) - φ = fun _ => -c := by
    funext x
    rw [Pi.sub_apply, sub_right_comm, sub_self, zero_sub]
  rw [d] at e
  have p : u.aubinMabuchi ν (u.shift c) (fun _ => -c) = -c := by
    simp [aubinMabuchi, segmentMean, integral_const, probReal_univ]
  rw [p] at e
  exact (sub_eq_iff_eq_add.mp e).trans ((add_comm _ _).trans (sub_eq_add_neg _ _).symm)

theorem Represents.ricciPrimitive_const (h : b.Represents u φ) (k : b.Represents v ψ)
    (hb : b.RegularLogVolume) (c : ℝ) :
    b.ricciPrimitive ν u v (fun _ => c) = c * b.meanScalar ν := by
  have e : (∫ _ in (0:ℝ)..1, c * b.meanScalar ν) = c * b.meanScalar ν := by simp
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  exact (integral_const_mul _ _).trans
    (congrArg (c * ·) ((h.between k hr).mean_traceRicci w ν hb))

theorem Represents.mabuchi_shift (h : b.Represents u φ) (hb : b.RegularLogVolume) (c : ℝ) :
    b.mabuchi ν (u.shift c) (fun x => φ x - c) = b.mabuchi ν u φ := by
  have e := h.ricciPrimitive_cocycle w ν (h.shift c) hb
  have d : (fun x => φ x - c) - φ = fun _ => -c := by
    funext x
    rw [Pi.sub_apply, sub_right_comm, sub_self, zero_sub]
  rw [d, h.ricciPrimitive_const w ν (h.shift c) hb] at e
  rw [mabuchi, mabuchi, h.aubinMabuchi_shift w ν, sub_eq_iff_eq_add.mp e,
    relativeEntropy, b.shift_ratio, relativeEntropy]
  ring

end Kahler.ComplexCover.Potential
