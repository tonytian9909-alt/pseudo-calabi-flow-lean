module

public import Kahler.CoverRicciChange
public import Kahler.CoverRicciContinuity
import Mathlib.Tactic.Ring

/-! # The two-point Mabuchi cocycle

Changing the Ricci representative adds the integral of a Laplacian.
Green symmetry and differentiation of the moving mean turn that term
into exactly the change of reference measure in the relative entropy.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.Represents
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : b.Represents u φ) (k : b.Represents v ψ)

include w h

theorem meanScalar_eq (hb : b.RegularLogVolume) : u.meanScalar ν = b.meanScalar ν := by
  have i {f : M → ℝ} (c : Continuous f) : Integrable f (u.probability ν) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (fun x => (u.frame u x).traceRicci) =
      fun x => (b.frame u x).traceRicci - u.laplacian (b.ratio u) x :=
    funext (b.traceRicci_change u u)
  rw [meanScalar, e, integral_sub (i (b.continuous_traceRicci u))
    (i (u.continuous_laplacian (b.smooth_ratio u))),
    u.mean_lap w ν (b.smooth_ratio u), sub_zero, h.mean_traceRicci w ν hb]
  rfl

include k

theorem ricciPrimitive_change :
    b.ricciPrimitive ν u v (ψ - φ) - u.ricciPrimitive ν u v (ψ - φ) =
      (∫ x, b.ratio u x ∂v.probability ν) - ∫ x, b.ratio u x ∂u.probability ν := by
  let δ := ψ - φ
  let F := b.ratio u
  let D (p : a.Potential) (r : ℝ) :=
    ∫ x, δ x * (p.frame (u.segment v r) x).traceRicci ∂(u.segment v r).probability ν
  have cd := a.continuous_test (h.diff k).twice
  have int (p : a.Potential) {χ ξ : M → ℝ} (hu : p.Represents u χ) (hv : p.Represents v ξ) :
      IntervalIntegrable (D p) MeasureTheory.volume 0 1 :=
    (show ContinuousOn (D p) (uIcc 0 1) by
      rw [uIcc_of_le zero_le_one]
      exact hu.ricci_integral_continuous w ν hv cd).intervalIntegrable
  have i := int b h k
  have j := int u u.represents_self (h.diff k)
  have d (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (u.segmentMean ν v F) (D b r - D u r) r := by
    let z := u.segment v r
    have reg {f : M → ℝ} (c : Continuous f) : Integrable f (z.probability ν) :=
      c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e : D u r = D b r + z.pairing ν δ F := by
      change (∫ x, δ x * (u.frame z x).traceRicci ∂z.probability ν) = _
      simp_rw [b.traceRicci_change u z, mul_sub]
      exact (integral_sub (reg (cd.mul (b.continuous_traceRicci z)))
        (reg (cd.mul (z.continuous_laplacian (b.smooth_ratio u))))).trans (sub_eq_add_neg _ _)
    rw [e, sub_add_cancel_left, z.pairing_comm w ν (h.diff k).twice (b.smooth_ratio u)]
    exact (h.diff k).segmentMean_deriv w ν (b.continuous_ratio u) hr
  change (∫ r in (0:ℝ)..1, D b r) - (∫ r in (0:ℝ)..1, D u r) = _
  rw [← intervalIntegral.integral_sub i j,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((h.diff k).segmentMean_continuous w ν (b.continuous_ratio u)) d (i.sub j)]
  simp only [segmentMean, segment_one, segment_zero]

/-- Only the original reference b needs regular log volume. -/
theorem mabuchi_cocycle (hb : b.RegularLogVolume) :
    b.mabuchi ν v ψ - b.mabuchi ν u φ = u.mabuchi ν v (ψ - φ) := by
  have ent := h.entropy_change w ν k
  rw [← h.ricciPrimitive_change w ν k] at ent
  rw [mabuchi, mabuchi, mabuchi, h.meanScalar_eq w ν hb,
    ← h.aubinMabuchi_cocycle w ν k, sub_eq_iff_eq_add.mp ent,
    ← h.ricciPrimitive_cocycle w ν k hb]
  ring

end Kahler.ComplexCover.Potential.Represents
