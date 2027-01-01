module

public import Kahler.CoverEnergy

/-! # Conformal invariance of the Dirichlet energy on curves

The inverse metric cancels the volume density already in a single
chart. A common Kähler class enters only for the normalization of the
integral. No regularity of the scalar test is needed for these identities.
-/
@[expose] public section
namespace Kahler
open Matrix MeasureTheory
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In complex dimension one the adjugate of the metric is the identity.
The contraction can use an arbitrary matrix, including a rank-one gradient
tensor or a complex Hessian. -/
theorem MatrixCalculus.det_mul_trace_inv_subsingleton [Subsingleton ι]
    {G : Matrix ι ι ℂ} (pos : 0 < G.det) (D : Matrix ι ι ℂ) :
    G.det.re * (D * G⁻¹).trace.re = D.trace.re := by
  have eq : G.det * (D * G⁻¹).trace = D.trace := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_subsingleton, Matrix.mul_smul,
      Matrix.mul_one, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ pos.ne']
  have h := congrArg Complex.re eq
  rw [Complex.mul_re, ← (Complex.pos_iff.mp pos).2, zero_mul, sub_zero] at h
  exact h

namespace ComplexCover.Potential
variable {κ X : Type*} [TopologicalSpace X] {a : ComplexCover ι κ X} (b : a.Potential)

/-- The density-weighted square of the complex gradient is independent
of the chosen metric on a complex curve. -/
theorem curve_length_sq (u : a.Potential) (h1 : Fintype.card ι = 1)
    (f : X → ℝ) (x : X) :
    Real.exp (b.ratio u x) * u.length f x ^ 2 = b.length f x ^ 2 := by
  let : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.le
  have hy := a.point_mem x
  have density := b.exp_ratio u hy
  rw [a.point_eq] at density
  have eq : Real.exp (b.ratio u x) * (u.chartNormSq f (a.index x) (a.point x)).re =
      (b.chartNormSq f (a.index x) (a.point x)).re := by
    rw [density, div_mul_eq_mul_div, div_eq_iff (Complex.pos_iff.mp (b.metric_det_pos hy)).1.ne',
      mul_comm _ (b.metric _ _).det.re, chartNormSq, chartNormSq,
      MatrixCalculus.det_mul_trace_inv_subsingleton (u.metric_det_pos hy),
      MatrixCalculus.det_mul_trace_inv_subsingleton (b.metric_det_pos hy)]
  have hz := congrArg (fun r => Real.sqrt r ^ 2) eq
  simpa only [Real.sqrt_mul (Real.exp_pos _).le, mul_pow, Real.sq_sqrt (Real.exp_pos _).le,
    length] using hz

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]

/-- The common probability normalization preserves conformal invariance. -/
theorem curve_energy_eq (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (h1 : Fintype.card ι = 1) (v : b.SameClass) (f : X → ℝ) :
    (b.energyFamily w ν v).energy f = (b.energyFamily w ν b.origin).energy f := by
  rw [MovingSlice.energy, MovingSlice.energy, MovingSlice.integral_volume, b.origin_volume]
  exact integral_congr_ae (ae_of_all _ (b.curve_length_sq v.val h1 f))

end ComplexCover.Potential
end Kahler
