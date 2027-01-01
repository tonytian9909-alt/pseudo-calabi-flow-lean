module

public import Kahler.CoverMap
public import Kahler.CoverProbability
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Volume under a holomorphic isometry

Compare the pushed source chart and the target chart on each common
measurable subset. Their density change is exactly the real Jacobian.
This argument uses neither equality of Kähler classes nor an a priori
total volume identity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential.MetricPull
open MeasureTheory Set ComplexCoordinates
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b b' : a.Potential} {σ : M → M}

theorem density_jacobian (h : b.MetricPull b' σ) (hol : a.MapsHolomorphically σ)
    {i j : κ} {y : ι → ℂ} (hi : y ∈ (a.e i).source)
    (hj : σ (a.e i y) ∈ (a.e j).target) :
    b'.density i y = |(fderiv ℝ (a.inCharts σ i j) y).det| *
      b.density j (a.inCharts σ i j y) := by
  rw [density, h hi hj]
  exact density_congruence ((hol.smooth hi hj).differentiableAt (by simp)) _

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The unnormalized formula is local and works also on a noncompact
space with a countable atlas. -/
theorem map_volume_homeomorph [Countable κ] {e : M ≃ₜ M}
    (h : b.MetricPull b' e) (hol : a.MapsHolomorphically e) :
    (b'.volume ν).map e = b.volume ν := by
  let u (i : κ) := (a.e i).transHomeomorph e
  let R (k : κ × κ) := (u k.1).target ∩ (a.e k.2).target
  have cover : (⋃ k, R k) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨i, hi⟩ := a.covers (e.symm x)
    obtain ⟨j, hj⟩ := a.covers x
    exact mem_iUnion.mpr ⟨(i,j), hi, hj⟩
  apply Measure.ext_of_iUnion_eq_univ cover
  rintro ⟨i,j⟩
  ext s hs
  have hm : MeasurableSet (s ∩ R (i,j)) :=
    hs.inter ((u i).open_target.inter (a.e j).open_target).measurableSet
  have sub : e ⁻¹' (s ∩ R (i,j)) ⊆ (a.e i).target := by
    intro x hx
    have : e.symm (e x) ∈ (a.e i).target := hx.2.1
    rwa [e.symm_apply_apply] at this
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply e.continuous.measurable hm, b'.volume_apply ν i (e.continuous.measurable hm) sub,
    (b.volume_agrees ν).apply j (S := s ∩ R (i,j)) (fun _ hx => hx.2.2)]
  have key := chartMeasure_eq_on ν (u i) (a.e j) (b'.density i) (b.density j)
    (fun _ hy => ((hol.smooth (i := i) (j := j) hy.1 hy.2).differentiableAt
      (by simp)).restrictScalars ℝ)
    (fun _ hy => h.density_jacobian hol (i := i) (j := j) hy.1 hy.2) hm inter_subset_right
  rw [chartMeasure_apply ν _ _ hm] at key
  exact key

variable [CompactSpace M] [T2Space M]

theorem map_volume [Countable κ] (h : b.MetricPull b' σ) (hol : a.MapsHolomorphically σ)
    (bij : Function.Bijective σ) : (b'.volume ν).map σ = b.volume ν :=
  map_volume_homeomorph ν
    (e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σ bij) hol.continuous) h hol

variable [Fintype κ]

theorem map_probability (h : b.MetricPull b' σ) (hol : a.MapsHolomorphically σ)
    (bij : Function.Bijective σ) : (b'.probability ν).map σ = b.probability ν := by
  have push := h.map_volume ν hol bij
  have mass : b.volume ν univ = b'.volume ν univ := by
    rw [← push, Measure.map_apply hol.continuous.measurable MeasurableSet.univ, preimage_univ]
  rw [probability, probability, Measure.map_smul _ hol.continuous.measurable.aemeasurable, push, mass]

theorem substitution (h : b.MetricPull b' σ) (hol : a.MapsHolomorphically σ)
    (bij : Function.Bijective σ) (f : M → ℝ) (hf : Continuous f) :
    (∫ x, f (σ x) ∂b'.probability ν) = ∫ x, f x ∂b.probability ν := by
  rw [← h.map_probability ν hol bij, integral_map hol.continuous.measurable.aemeasurable
    hf.aestronglyMeasurable]

end Kahler.ComplexCover.Potential.MetricPull
