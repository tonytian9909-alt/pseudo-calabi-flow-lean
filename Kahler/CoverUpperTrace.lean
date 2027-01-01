module

public import Kahler.TraceOrder

/-! # Tracing an upper bound for the complex Hessian -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian Matrix
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- The form bound ∂∂̄v ≤ L u in every chart over x. -/
def HessianUpperAt (u : a.Potential) (v : X → ℝ) (L : ℝ) (x : X) : Prop :=
  ∀ i y, y ∈ (a.e i).source → a.e i y = x →
    ((L : ℂ) • u.metric i y -
      gram ComplexCoordinates.X Y (complexify (v ∘ a.e i)) y).PosSemidef

/-- Contract against any second metric k. The bound is one-sided
and does not require a sign condition on L. -/
theorem HessianUpperAt.laplacian {u : a.Potential} {v : X → ℝ} {L : ℝ} {x : X}
    (h : u.HessianUpperAt v L x) (k : a.Potential) :
    k.laplacian v x ≤ L * Wedge.trace (u.frame k x).w := by
  have tr := k.trace_metric_nonneg x (h _ _ (a.point_mem x) (a.point_eq x))
  rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, ← u.frame_T_center k, u.frame_T_re] at tr
  exact sub_nonneg.mp tr

end Kahler.ComplexCover.Potential
