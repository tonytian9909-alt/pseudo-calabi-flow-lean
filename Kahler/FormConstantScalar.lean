module

public import Kahler.OriginalScalar
public import Kahler.Energy.CscK
import Kahler.Energy.CoverAubinDensity

/-! # Constant scalar curvature on the original charts

Fix one real number for every point in every chart. This condition agrees
both with the normal-frame definition on an atlas carrying potentials
and with its restriction to a finite atlas of local primitives.
-/
@[expose] public section
namespace Kahler.ComplexCover
open ComplexHessian MatrixCalculus ComplexCoordinates
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

def Form.ConstantScalar [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form) : Prop :=
  ∃ c : ℝ, ∀ i y, y ∈ (a.e i).source →
    ((G.coeff i y)⁻¹ * (-gram X Y (logDet (G.coeff i)) y)).trace.re = c

/-- Compare any pointwise scalar with its expression on a covering
family of charts. Neither finiteness nor a distance on M is needed. -/
theorem Form.constantScalar_iff_of_chart [TopologicalSpace M] {a : ComplexCover ι κ M}
    {G : a.Form} (s : M → ℝ)
    (eq : ∀ i y, y ∈ (a.e i).source → s (a.e i y) =
      ((G.coeff i y)⁻¹ * (-gram X Y (logDet (G.coeff i)) y)).trace.re) :
    G.ConstantScalar ↔ ∃ c : ℝ, ∀ x, s x = c := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun x => ?_⟩
    have e := eq _ _ (a.point_mem x)
    rw [a.point_eq] at e
    exact e.trans (h _ _ (a.point_mem x))
  · rintro ⟨c,h⟩
    exact ⟨c,fun i y hy => (eq i y hy).symm.trans (h _)⟩

variable [MetricSpace M] {a : ComplexCover ι κ M}

theorem Form.constantScalar_metric_iff (u : a.Potential) :
    (metric u).ConstantScalar ↔ u.ConstantScalar :=
  Form.constantScalar_iff_of_chart u.scalarCurvature fun _ _ hy => u.traceRicci_chart u hy

theorem Form.LocallyKahler.constantScalar_iff [CompactSpace M]
    {G H : a.Form} (h : G.LocallyKahler) (k : H.LocallyKahler)
    {u : h.atlas.Potential}
    (eq : ∀ i y, y ∈ (h.atlas.e i).source → u.metric i y = H.coeff (h.old i) y) :
    H.ConstantScalar ↔ u.ConstantScalar :=
  Form.constantScalar_iff_of_chart u.scalarCurvature fun _ _ hy => h.scalar_chart k eq hy

end Kahler.ComplexCover
