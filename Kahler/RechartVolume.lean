module

public import Kahler.BallRefinement
public import Kahler.CoverProbability

/-! # Agreement of Kähler volumes before and after reparametrization

Each new chart has exactly its old target. The real Jacobian accounts
for the change in the determinant density, so even a chart selected
several times with different scalings yields the same measure.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart
open Filter ComplexCoordinates MatrixCalculus MeasureTheory Set
open scoped Topology

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) (b : a.Potential) {i : J} {y : ι → ℂ}

theorem density (hy : y ∈ (r.atlas.e i).source) :
    (r.pull b).density i y =
      |(fderiv ℝ (r.change i) y).det| * b.density (r.old i) (r.change i y) := by
  rw [abs_det_fderiv (f := r.change i) ((r.hol i).differentiable (by simp) y),
    Potential.density, r.metric b hy, det_congruence, Complex.re_ofReal_mul]
  rfl

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem chart (i : J) :
    chartMeasure ν (r.atlas.e i) ((r.pull b).density i) =
      chartMeasure ν (a.e (r.old i)) (b.density (r.old i)) := by
  have eq (y) (hy : y ∈ (r.atlas.e i).source) :
      (a.e (r.old i)).symm ∘ r.atlas.e i =ᶠ[𝓝 y] r.change i := by
    filter_upwards [(r.atlas.e i).open_source.mem_nhds hy] with z hz
    exact (a.e _).left_inv (r.mem hz)
  have h := chartMeasure_overlap ν (r.atlas.e i) (a.e (r.old i)) ((r.pull b).density i)
    (b.density (r.old i))
    (fun y hy => (((r.hol i).differentiable (by simp) y).restrictScalars ℝ).congr_of_eventuallyEq
      (eq y hy.1))
    (fun y hy => by
      rw [(eq y hy.1).fderiv_eq (𝕜 := ℝ),
        show (a.e (r.old i)).symm (r.atlas.e i y) = r.change i y from (eq y hy.1).eq_of_nhds]
      exact r.density b hy.1)
  have ht : (r.atlas.e i).target ∩ (a.e (r.old i)).target = (r.atlas.e i).target := inter_self _
  rw [ht, chartMeasure_restrict_target,
    show (r.atlas.e i).target = (a.e (r.old i)).target from rfl, chartMeasure_restrict_target] at h
  exact h

theorem volume [Countable κ] [Countable J] : (r.pull b).volume ν = b.volume ν :=
  ((r.pull b).volume_unique ν fun i => (b.volume_chart ν (r.old i)).trans (r.chart b ν i).symm).symm

theorem probability [Fintype κ] [Fintype J] : (r.pull b).probability ν = b.probability ν := by
  rw [Potential.probability, Potential.probability, r.volume]

end Kahler.ComplexCover.Rechart
