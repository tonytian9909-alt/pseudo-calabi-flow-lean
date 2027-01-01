module

public import Kahler.TestDensity
public import Kahler.RechartDescent
import Mathlib.Topology.DenseEmbedding

/-! # Determining continuous linear functionals by variations of a Kähler potential

Small signed multiples of any fourth-order test are admissible. The step
size depends on the test. Cancel it before invoking uniform density, so no
estimates on the Hessians of the approximating functions are needed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter ComplexCoordinates ComplexHessian
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι]

theorem denseRange_test4 [MetricSpace M] [CompactSpace M] (a : ComplexCover ι κ M) :
    DenseRange (fun g : a.Test4 => (⟨g.val, a.continuous_test4 g⟩ : C(M, ℝ))) := by
  refine Metric.denseRange_iff.mpr fun f ε he => ?_
  obtain ⟨g,near⟩ := a.approximate_test4 f.continuous (half_pos he)
  refine ⟨g,lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [dist_comm]
  exact (ContinuousMap.dist_le (half_pos he).le).mpr fun x => by
    rw [Real.dist_eq]
    exact near x

namespace Potential
variable [DecidableEq ι]

/-- The permitted interval is simultaneous over all charts and both
signs of the variation, for the fixed direction g. -/
theorem eventually_admissible [TopologicalSpace M] [CompactSpace M]
    {a : ComplexCover ι κ M} (b : a.Potential) (g : a.Test4) :
    ∀ᶠ t : ℝ in 𝓝 0, b.admissible (t • g.val) := by
  obtain ⟨I,op,h₀,u,_,metric⟩ := b.form_path (Form.hess_local g.property)
  filter_upwards [op.mem_nhds h₀] with t ht
  refine b.admissible_iff.mpr ⟨(t • g).property,?_⟩
  intro i y hy
  have d := (PotentialChart.smooth_complexify ((g.property i).of_le
    (show (2 : WithTop ℕ∞) ≤ 4 by decide))).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have scale : a.hessian (t • g.val) i y = t • a.hessian g.val i y := by
    simpa only [zero_mul, add_zero, zero_smul] using! gram_real_linear X Y t 0 d d
  have m : (u t).metric i y = b.metric i y + t • a.hessian g.val i y := metric t ht i y hy
  rw [scale, ← m]
  exact (u t).positive i y hy

/-- Agreement on potentials representing the fixed class determines a
continuous linear functional on all continuous real functions. -/
theorem eq_of_variations [MetricSpace M] [CompactSpace M] {a : ComplexCover ι κ M}
    (b : a.Potential) {T S : C(M, ℝ) →L[ℝ] ℝ}
    (eq : ∀ (v : a.Potential) (g : C(M, ℝ)), b.Represents v g → T g = S g) : T = S := by
  refine DFunLike.coe_injective (a.denseRange_test4.equalizer T.continuous S.continuous ?_)
  funext g
  let f : C(M, ℝ) := ⟨g.val, a.continuous_test4 g⟩
  have small := (b.eventually_admissible g).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,v,rep⟩ := (eventually_mem_nhdsWithin.and small).exists
  have h := eq v (t • f) rep
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ (ne_of_gt ht) h

end Potential
end Kahler.ComplexCover
