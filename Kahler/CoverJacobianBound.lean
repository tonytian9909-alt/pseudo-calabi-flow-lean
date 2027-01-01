module

public import Kahler.CoverRicciChange
public import Kahler.CoverMomentGreen
import Mathlib.Tactic.Linarith

/-! # Laplacian bound for the logarithmic Jacobian

The upper bound on the moving Ricci form sets the coefficient of the
potential. The lower bound on the reference Ricci form may have a
different constant. Tracing first against an arbitrary metric makes
the cancellation independent of any metric comparison.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix MatrixCalculus ComplexCoordinates
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section Trace

variable [TopologicalSpace M] {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}

theorem Represents.metric_eq_of_zero (h : b.Represents u 0)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) : u.metric i y = b.metric i y := by
  exact sub_left_injective ((h.gram hy).symm.trans (b.represents_self.gram hy))

theorem Represents.laplacian_eq_of_zero (h : b.Represents u 0) :
    u.laplacian = b.laplacian := by
  funext f x
  rw [Potential.laplacian, Potential.laplacian, chartLap, chartLap,
    h.metric_eq_of_zero (a.point_mem x)]

theorem Represents.laplacian_along (h : b.Represents u φ) (v : a.Potential) (x : M) :
    v.laplacian φ x = ((u.frame v x).T 0).re - ((b.frame v x).T 0).re := by
  rw [Potential.laplacian, chartLap, h.gram (a.point_mem x), mul_sub, trace_sub,
    Complex.sub_re, frame_T_center, frame_T_center]

theorem frame_T_self (b : a.Potential) (x : M) :
    ((b.frame b x).T 0).re = Fintype.card ι := by
  rw [frame_T_center, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (b.metric_det_pos (a.point_mem x)).ne')]
  simp

/-- A positive form has nonnegative trace in any metric. -/
theorem trace_metric_nonneg (v : a.Potential) (x : M) {S : Matrix ι ι ℂ}
    (hs : S.PosSemidef) :
    0 ≤ ((v.metric (a.index x) (a.point x))⁻¹ * S).trace.re := by
  obtain ⟨ha, _, hg⟩ := (v.frame_metric_germ v x).self_of_nhds
  rw [(v.coordinates v x).center, show (v.frame v x).g₀ 0 = 1 from (v.frame v x).base] at hg
  rw [← relative_trace_change ha hg (H := S) rfl, inv_one, one_mul]
  exact (Complex.nonneg_iff.mp (hs.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem traceRicci_upper (u v : a.Potential) {A : ℝ}
    (upper : ∀ i y, y ∈ (a.e i).source →
      ((A : ℂ) • u.metric i y - u.chartRicci i y).PosSemidef)
    (x : M) : (u.frame v x).traceRicci ≤ A * ((u.frame v x).T 0).re := by
  have hr := u.traceRicci_chart v (a.point_mem x)
  rw [point_eq] at hr
  have h := v.trace_metric_nonneg x (upper _ _ (a.point_mem x))
  rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, ← hr, ← frame_T_center] at h
  exact sub_nonneg.mp h

end Trace

variable [MetricSpace M] {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}
  {A B : ℝ}

theorem Represents.jacobian_laplacian_along (h : b.Represents u φ)
    (lower : ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (B : ℂ) • b.metric i y).PosSemidef)
    (upper : ∀ i y, y ∈ (a.e i).source →
      ((A : ℂ) • u.metric i y - u.chartRicci i y).PosSemidef)
    (v : a.Potential) (x : M) :
    -((A + B) * ((b.frame v x).T 0).re) ≤
      v.laplacian (fun y => b.ratio u y + A * φ y) x := by
  have hp : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  have e := v.laplacian_linear (b.smooth_ratio u) hp 1 A x
  simp only [one_mul, h.laplacian_along v x] at e
  rw [e]
  linarith only [b.traceRicci_change u v x, b.traceRicci_lower v lower x,
    u.traceRicci_upper v upper x]

/-- The scalar bound in (6.29), with dimension in the complex convention. -/
theorem Represents.jacobian_laplacian_lower (h : b.Represents u φ)
    (lower : ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (A : ℂ) • b.metric i y).PosSemidef)
    (upper : ∀ i y, y ∈ (a.e i).source →
      ((A : ℂ) • u.metric i y - u.chartRicci i y).PosSemidef)
    (x : M) :
    -(2 * A * Fintype.card ι) ≤ b.laplacian (fun y => b.ratio u y + A * φ y) x := by
  simpa only [frame_T_self, two_mul] using h.jacobian_laplacian_along lower upper b x

end Kahler.ComplexCover.Potential
