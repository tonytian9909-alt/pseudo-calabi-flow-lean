module

public import Kahler.CoverJacobianBound

/-! # Metric comparison and an implicit potential step

Both formulas use the inverse of u for the contraction. The implicit
step keeps the factor t on the Laplacian, including at t = 0.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Matrix
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

theorem frame_T_re (b u : a.Potential) (x : M) :
    ((b.frame u x).T 0).re = Wedge.trace (b.frame u x).w :=
  congrArg Complex.re (b.frame u x).value

/-- Pointwise form of trace monotonicity in the chosen chart. -/
theorem trace_mono_at (b u v : a.Potential) {r : ℝ} (x : M)
    (h : (v.metric (a.index x) (a.point x) -
      (r : ℂ) • b.metric (a.index x) (a.point x)).PosSemidef) :
    r * Wedge.trace (b.frame u x).w ≤ Wedge.trace (v.frame u x).w := by
  have g := u.trace_metric_nonneg x h
  rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, ← v.frame_T_center u, ← b.frame_T_center u,
    v.frame_T_re, b.frame_T_re] at g
  exact sub_nonneg.mp g

/-- Contract the form inequality v ≥ r b against an arbitrary metric u. -/
theorem trace_mono (b u v : a.Potential) {r : ℝ}
    (h : ∀ i y, y ∈ (a.e i).source →
      (v.metric i y - (r : ℂ) • b.metric i y).PosSemidef) (x : M) :
    r * Wedge.trace (b.frame u x).w ≤ Wedge.trace (v.frame u x).w :=
  b.trace_mono_at u v x (h _ _ (a.point_mem x))

namespace Represents
variable {b u g : a.Potential} {t : ℝ}

theorem implicit_laplacian_along (h : g.Represents u (fun x => -t * b.ratio g x))
    (k : a.Potential) (x : M) :
    t * k.laplacian (b.ratio g) x =
      Wedge.trace (g.frame k x).w - Wedge.trace (u.frame k x).w := by
  have e : k.laplacian (fun y => -t * b.ratio g y) x = -t * k.laplacian (b.ratio g) x := by
    simpa only [zero_mul, add_zero] using!
      k.laplacian_linear (b.smooth_ratio g) (b.smooth_ratio g) (-t) 0 x
  rw [neg_mul] at e
  rw [← neg_inj, ← e, h.laplacian_along, g.frame_T_re, u.frame_T_re, neg_sub]

theorem implicit_laplacian (h : g.Represents u (fun x => -t * b.ratio g x)) (x : M) :
    t * u.laplacian (b.ratio g) x = Wedge.trace (g.frame u x).w - Fintype.card ι := by
  rw [h.implicit_laplacian_along, ← u.frame_T_re u, u.frame_T_self]

end Represents
end Kahler.ComplexCover.Potential
