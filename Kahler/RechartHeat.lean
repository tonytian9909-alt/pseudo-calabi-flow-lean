module

public import Kahler.RechartJoint
public import Kahler.RechartNormalization
public import Kahler.Heat.HeatTrace

/-! # Classical heat solutions and initial traces under a change of charts

The parameter domain of joint regularity can include either time endpoint.
The heat equation itself is imposed only at positive times. The real
generator is twice the complex Laplacian on both atlases. In particular,
transferring a solution does not rescale time or change the initial datum.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set MeasureTheory
open scoped Manifold ContDiff

variable {ι κ M J : Type*} [Fintype ι]

namespace Rechart
section
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (r : a.Rechart J)

theorem joint_contMDiffOn_iff {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} (hk : k ≤ ∞) (D : Set P) (u : P × M → F) :
    (letI := r.atlas.realAtlas
     ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,P) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,F) k u (D ×ˢ univ)) ↔
    (letI := a.realAtlas
     ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,P) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,F) k u (D ×ˢ univ)) :=
  (r.atlas.joint_contMDiffOn_iff hk D u).trans
    ((r.joint_iff hk D (fun t x => u (t,x))).trans (a.joint_contMDiffOn_iff hk D u).symm)

variable [DecidableEq ι] {b : a.Potential} {v : r.atlas.Potential}

/-- An independent choice of chart extensions for the same metric gives
the same real heat equation. -/
theorem heatEvolution_iff_of_zero (z : (r.pull b).Represents v 0) (u : ℝ → C(M, ℝ)) :
    v.HeatEvolution u ↔ b.HeatEvolution u := by
  have reg := r.joint_contMDiffOn_iff le_rfl (Ioi 0) (fun p : ℝ × M => u p.1 p.2)
  have lap (t : ℝ) (ht : a.Twice (u t)) : v.laplacian (u t) = b.laplacian (u t) :=
    (congrFun z.laplacian_eq_of_zero (u t)).trans (r.laplacian b ht)
  constructor
  · intro h
    refine ⟨reg.mp h.smooth,fun t ht x => ?_⟩
    have s := r.twice_iff.mp (h.space t ht)
    rw [b.leviCivitaLaplacian_eq s, ← lap t s]
    exact h.time t ht x
  · intro h
    refine ⟨reg.mpr h.smooth,fun t ht x => ?_⟩
    have s := h.space t ht
    rw [v.leviCivitaLaplacian_eq (r.twice s), lap t s]
    exact h.time t ht x

variable (b : a.Potential) (u : ℝ → C(M, ℝ))

theorem heatEvolution_iff : (r.pull b).HeatEvolution u ↔ b.HeatEvolution u :=
  r.heatEvolution_iff_of_zero (r.pull b).represents_self u

theorem heatPath_iff : (r.pull b).HeatPath u ↔ b.HeatPath u :=
  ⟨fun h => ⟨(r.heatEvolution_iff b u).mp h.toHeatEvolution,h.cont⟩,
   fun h => ⟨(r.heatEvolution_iff b u).mpr h.toHeatEvolution,h.cont⟩⟩

theorem heatSolvable_iff : (r.pull b).HeatSolvable ↔ b.HeatSolvable := by
  simp only [Potential.HeatSolvable, r.heatPath_iff]

variable [MeasurableSpace M] [BorelSpace M]

theorem riemannianVolume [Countable κ] [Countable J] :
    (r.pull b).riemannianVolume = b.riemannianVolume := by
  rw [(r.pull b).riemannianVolume_eq, b.riemannianVolume_eq, r.volume]

theorem riemannianProbability [Countable κ] [Countable J] :
    (r.pull b).riemannianProbability = b.riemannianProbability := by
  rw [Potential.riemannianProbability, Potential.riemannianProbability, r.riemannianVolume]

end

variable [DecidableEq ι] [MetricSpace M] [Fintype κ] [Fintype J]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} (r : a.Rechart J)
  {b : a.Potential} {v : r.atlas.Potential}

theorem meanSquareTrace_iff_of_zero (z : (r.pull b).Represents v 0)
    (u : ℝ → C(M, ℝ)) (f : C(M, ℝ)) :
    v.MeanSquareTrace u f ↔ b.MeanSquareTrace u f := by
  let ν := (MeasureTheory.volume : Measure (ι → ℂ))
  have eq : v.riemannianProbability = b.riemannianProbability := by
    rw [← v.probability_eq_riemannian ν, z.probability_eq_of_zero, r.probability,
      b.probability_eq_riemannian]
  simp only [Potential.MeanSquareTrace, eq]

theorem heatExistence_iff_of_zero (z : (r.pull b).Represents v 0) :
    v.HeatExistence ↔ b.HeatExistence := by
  simp only [Potential.HeatExistence, r.heatEvolution_iff_of_zero z, r.meanSquareTrace_iff_of_zero z]

theorem heatExistence_iff_of_represents {k : a.Potential} {φ : M → ℝ}
    (p : b.Represents k φ) (q : (r.pull b).Represents v φ) :
    v.HeatExistence ↔ k.HeatExistence :=
  r.heatExistence_iff_of_zero (q.zero_of_same (r.represents p))

theorem heatExistence_iff (b : a.Potential) : (r.pull b).HeatExistence ↔ b.HeatExistence :=
  r.heatExistence_iff_of_zero (r.pull b).represents_self

end Rechart

theorem Potential.HeatExistence.onBalls [DecidableEq ι] [MetricSpace M] [Fintype κ]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {a : ComplexCover ι κ M} {b : a.Potential} (h : b.HeatExistence) :
    b.onBalls.HeatExistence :=
  (a.ballRechart.heatExistence_iff b).mpr h

end Kahler.ComplexCover
