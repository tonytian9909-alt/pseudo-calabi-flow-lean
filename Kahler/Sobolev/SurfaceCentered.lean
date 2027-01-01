module

public import Kahler.Sobolev.SurfaceMoments
public import Kahler.CurveTransfer
import Kahler.ChartOscillation
import Kahler.LocalMeanGluing
import Kahler.SquareImage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Positivity

/-! # The centered W¹,¹ to L² estimate on a compact connected curve

A real linear identification with the plane fixes the Haar measure
used in both integral comparisons. The conclusion uses the mean
with respect to the Riemannian probability volume.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Metric Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X} (b : a.Potential)

/-- The constant depends only on the fixed background, before any
choice of moment order, density threshold or moving metric. -/
theorem surface_centered (one : Fintype.card ι = 1) : b.SurfaceCentered := by
  let L : (ℝ × ℝ) ≃L[ℝ] (ι → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex, one])
  let ν : Measure (ι → ℂ) := MeasureTheory.volume.map L
  let : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map
    ((MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume)
  let : b.riemannianProbability.IsOpenPosMeasure := by
    rw [← b.probability_eq_riemannian ν]
    infer_instance
  let P (f : X → ℝ) := ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source
  let E (f : X → ℝ) := ∫ y, b.differentialNorm f y ∂b.riemannianProbability
  suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, P f → Continuous f →
      (∫ y, (f y - ∫ z, f z ∂b.riemannianProbability)^2 ∂b.riemannianProbability) ≤
        C * (E f)^2 by
    obtain ⟨C,hC,h⟩ := this
    let := a.realAtlas
    exact ⟨C,hC,fun f hf => h f hf (contMDiff_of_charts hf).continuous⟩
  apply global_centered_of_local b.riemannianProbability P E
  intro x
  obtain ⟨i,hi⟩ := a.covers x
  let p := L.symm ((a.e i).symm x)
  have hp : L p = (a.e i).symm x := L.apply_symm_apply _
  have mem : p ∈ L ⁻¹' (a.e i).source := by
    rw [mem_preimage, hp]
    exact (a.e i).map_target hi
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (((a.e i).open_source.preimage L.continuous).mem_nhds mem)
  have sub' := image_subset_iff.mpr sub
  have op := (a.e i).isOpen_image_of_subset_source (L.isOpenMap (ball p r) isOpen_ball)
    ((image_mono ball_subset_closedBall).trans sub')
  refine ⟨_,op,⟨L p,mem_image_of_mem _ (mem_ball_self hr),?_⟩,?_⟩
  · rw [hp, (a.e i).right_inv hi]
  · exact b.local_oscillation_of_chart ν ((isCompact_closedBall p r).image L.continuous) sub'
      op.measurableSet (image_mono (image_mono ball_subset_closedBall))
      (K := 4 * ‖L.toContinuousLinearMap‖^2) (by positivity) (square_sobolev_image L p hr)

/-- On a connected curve all represented metrics with a density
moment bound share a centered estimate with gain two. -/
theorem curve_moving (one : Fintype.card ι = 1) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {p B : ℝ} (hp : 1 < p) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (b.energyFamily w ν v).densityMoment p ≤ B →
      (b.energyFamily w ν v).CenteredSobolev 2 C :=
  curve_moving_of_moments one w ν hp hB (fun hq => (b.surface_centered one).moments hq)

/-- The full represented class is allowed without smooth approximation
or enlarging the density budget. -/
theorem curve_estimates (one : Fintype.card ι = 1) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    UniformMovingPoincare (b.energyFamily w ν) ∧ UniformMovingSobolev 1 (b.energyFamily w ν) :=
  uniform_moving_of_centered Nat.one_pos one_lt_two (by simp)
    (fun _ _ hp hB => b.curve_moving one w ν hp hB)

end Kahler.ComplexCover.Potential
