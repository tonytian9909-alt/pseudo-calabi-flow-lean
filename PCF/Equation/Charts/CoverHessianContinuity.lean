module

public import PCF.Equation.Charts.CoverHessian
import Kahler.UpperClassical
import Kahler.CoverSegment
import Mathlib.Tactic.NormNum

/-! # Parameter continuity of the chart metric

The little Hölder two-jet gives joint continuity of the complex Hessian.
The domain and the volume formula both use this same metric.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler ComplexHessian Filter
open PotentialChart (complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

section
variable (s : Site a)

omit [CompactSpace X] in
theorem twice_at (u : E) :
    ContDiffAt ℝ 2 (complexify ((fun x => c.ev x (ι u)) ∘ a.e s.1)) s.2.val :=
  contDiff_ofReal ((c.coordinates.regular u s.1).contDiffAt ((a.e s.1).open_source.mem_nhds s.2.property))

omit [CompactSpace X] in
theorem metric_split (u : E) :
    c.metric s u = c.family.b.metric s.1 s.2.val + gram ComplexCoordinates.X
      ComplexCoordinates.Y (complexify ((fun x => c.ev x (ι u)) ∘ a.e s.1)) s.2.val := by
  simpa only [one_mul, one_smul] using! gram_real_linear ComplexCoordinates.X
    ComplexCoordinates.Y 1 1 ((c.family.b.smooth_at s.2.property).of_le (by norm_num))
      (c.twice_at s u)

theorem continuous_metric : Continuous (c.metric s) := by
  have h : Continuous (fun u => a.hessian (fun x => c.ev x (ι u)) s.1 s.2.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (c.coordinates.chartHessian u s.2.property).value.comp
        (f := fun v => (v,s.2.val)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (continuous_const.add h).congr (fun u => (c.metric_split s u).symm)

end

omit [CompactSpace X] in
theorem domain_iff (u : E) : u ∈ c.domain ↔ ∀ x, (c.metric x u).PosDef := by
  constructor
  · intro h x
    rw [c.metric_split]
    exact h _ _ x.2.property
  · intro h i y hy
    have g := h ⟨i,y,hy⟩
    rw [c.metric_split] at g
    exact g

end PCF.Flow.CoverChart
