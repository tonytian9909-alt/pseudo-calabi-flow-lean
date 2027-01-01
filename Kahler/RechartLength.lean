module

public import Kahler.RechartNormalization
public import Kahler.CoverEnergy
public import Kahler.Energy.CscK

/-! # Intrinsic length and scalar curvature on a refined cover

Coordinate changes are invertible, so the gradient comparison holds even
for functions which are not differentiable at the point in question.
The extension of a local potential beyond its chart is immaterial.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter ComplexCoordinates MatrixCalculus
open PotentialChart (complexify)
open scoped ContDiff Topology

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}

theorem Potential.Represents.length_eq_of_zero (z : b.Represents u 0) :
    u.length = b.length := by
  funext f x
  rw [Potential.length, Potential.length, Potential.chartNormSq, Potential.chartNormSq,
    z.metric_eq_of_zero (a.point_mem x)]

theorem Potential.Represents.scalar_eq_of_zero (z : b.Represents u 0) (x : M) :
    (u.frame u x).traceRicci = (b.frame b x).traceRicci := by
  have hy := a.point_mem x
  have eq : u.metric (a.index x) =ᶠ[𝓝 (a.point x)] b.metric (a.index x) :=
    ((a.e _).open_source.eventually_mem hy).mono fun _ hz => z.metric_eq_of_zero hz
  have ric : u.chartRicci (a.index x) (a.point x) = b.chartRicci (a.index x) (a.point x) := by
    unfold Potential.chartRicci
    congr 1
    apply ComplexHessian.gram_congr
    exact eq.mono fun _ e => congrArg (fun A : Matrix ι ι ℂ => Complex.log A.det) e
  rw [← a.point_eq x, u.traceRicci_chart u hy, b.traceRicci_chart b hy, ric, z.metric_eq_of_zero hy]

namespace Rechart
variable (r : a.Rechart J)

theorem length (u : a.Potential) : (r.pull u).length = u.length := by
  funext f x
  let j := r.atlas.index x
  let z := r.atlas.point x
  have hy : z ∈ (r.atlas.e j).source := r.atlas.point_mem x
  have d := localBiholomorphism
    (show ContDiffAt ℂ 4 (r.change j) z from ((r.hol j).of_le (by simp)).contDiffAt)
    (r.unit j z)
  have h := MixedGradient.norm_change (r.unit j z) (r.metric u hy)
    (d.gradient (complexify (f ∘ a.e (r.old j))))
  rw [← r.atlas.point_eq x, (r.pull u).length_chart f hy, r.apply, u.length_chart f (r.mem hy)]
  exact congrArg (fun t : ℂ => Real.sqrt t.re) h

variable {v : r.atlas.Potential}

theorem length_of_represents (p : b.Represents u φ) (q : (r.pull b).Represents v φ) :
    v.length = u.length :=
  (q.zero_of_same (r.represents p)).length_eq_of_zero.trans (r.length u)

theorem scalar_of_represents (p : b.Represents u φ) (q : (r.pull b).Represents v φ) (x : M) :
    (v.frame v x).traceRicci = (u.frame u x).traceRicci :=
  ((q.zero_of_same (r.represents p)).scalar_eq_of_zero x).trans (r.traceRicci u u x)

end Rechart
end

namespace Rechart
variable [MetricSpace M] {a : ComplexCover ι κ M} (r : a.Rechart J)
  {b u : a.Potential} {φ : M → ℝ} {v : r.atlas.Potential}

theorem constantScalar_iff (p : b.Represents u φ) (q : (r.pull b).Represents v φ) :
    v.ConstantScalar ↔ u.ConstantScalar := by
  simp only [Potential.ConstantScalar, r.scalar_of_represents p q]

end Rechart
end Kahler.ComplexCover
