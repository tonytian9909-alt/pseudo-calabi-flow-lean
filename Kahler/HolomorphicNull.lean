module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

/-! # Haar-null zero sets of holomorphic functions on convex domains -/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {U : Set E} {h : E → ℂ} {q : E}

/-- Each complex line through a nonzero point meets the zero set in a
discrete subset of the parameter domain, including the constant-line case. -/
private theorem line_ae_ne (ho : IsOpen U) (hc : Convex ℝ U)
    (hd : ∀ y ∈ U, DifferentiableAt ℂ h y) (hq : q ∈ U) (hn : h q ≠ 0) (v : E) :
    ∀ᵐ t : ℂ, q + t • v ∈ U → h (q + t • v) ≠ 0 := by
  let f (t : ℂ) := q + t • v
  have op : IsOpen (f ⁻¹' U) := ho.preimage (by unfold f; fun_prop)
  have cv : Convex ℝ (f ⁻¹' U) :=
    hc.affine_preimage (AffineMap.const ℝ ℂ q +
      ((LinearMap.toSpanSingleton ℂ E v).restrictScalars ℝ).toAffineMap)
  have d : DifferentiableOn ℂ (h ∘ f) (f ⁻¹' U) := by
    intro t ht
    have df : DifferentiableAt ℂ f t := by unfold f; fun_prop
    exact ((hd (f t) ht).comp t df).differentiableWithinAt
  have zero : 0 ∈ f ⁻¹' U := by simpa [f] using hq
  have nz := (d.analyticOnNhd op).eqOn_zero_or_eventually_ne_zero_of_preconnected
    cv.isPreconnected
  refine (ae_restrict_iff' (p := fun t => (h ∘ f) t ≠ 0) op.measurableSet).mp ?_
  apply ae_restrict_le_codiscreteWithin op.measurableSet
  exact nz.resolve_left fun e => hn (by simpa [f] using e zero)

/-- Fubini first chooses one nonzero complex dilation working for almost
every direction. Its pushforward is another Haar measure, so it has
the same null sets. No regularity is required outside the domain. -/
theorem holomorphic_ae_ne_of_convex [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (ho : IsOpen U) (hc : Convex ℝ U)
    (hd : ∀ y ∈ U, DifferentiableAt ℂ h y) (hq : q ∈ U) (hn : h q ≠ 0) :
    ∀ᵐ y ∂ν.restrict U, h y ≠ 0 := by
  have := FiniteDimensional.proper ℂ E
  let P (y : E) := y ∈ U → h y ≠ 0
  have hm : MeasurableSet {y | P y} := by
    have co : ContinuousOn h U := fun y hy => (hd y hy).continuousAt.continuousWithinAt
    have eq : {y | P y} = Uᶜ ∪ (U ∩ h ⁻¹' {0}ᶜ) := by
      ext y
      by_cases hy : y ∈ U <;> simp [P, hy]
    rw [eq]
    exact ho.measurableSet.compl.union
      (co.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl).measurableSet
  have slices : ∀ᵐ t : ℂ, ∀ᵐ v ∂ν, P (q + t • v) := by
    have m : MeasurableSet {p : E × ℂ | P (q + p.2 • p.1)} :=
      hm.preimage (show Measurable (fun p : E × ℂ => q + p.2 • p.1) by fun_prop)
    exact (Measure.ae_ae_comm (p := fun v t => P (q + t • v)) m).mp
      (Eventually.of_forall (line_ae_ne ho hc hd hq hn))
  obtain ⟨t, good, ht⟩ := (slices.and (volume.ae_ne 0)).exists
  let e := (LinearEquiv.smulOfNeZero ℂ E t ht).toContinuousLinearEquiv
  have dilated : ∀ᵐ y ∂ν.map e, P (q + y) :=
    (ae_map_iff e.continuous.aemeasurable
      (hm.preimage (show Measurable (q + ·) by fun_prop))).mpr good
  have translated : ∀ᵐ y ∂ν, P (q + y) :=
    (Measure.absolutelyContinuous_isAddHaarMeasure ν (ν.map e)).ae_le dilated
  apply (ae_restrict_iff' ho.measurableSet).mpr
  have mp := measurePreserving_add_left ν q
  simpa only [mp.map_eq] using (ae_map_iff mp.measurable.aemeasurable hm).mpr translated

/-- A holomorphic function nonzero somewhere in a coordinate ball is
nonzero almost everywhere for any additive Haar measure. -/
theorem holomorphic_ae_ne {ι : Type*} [Fintype ι]
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {z q : ι → ℂ} {R : ℝ} {h : (ι → ℂ) → ℂ}
    (hg : ∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) (hq : q ∈ ball z R) (hn : h q ≠ 0) :
    ∀ᵐ y ∂ν.restrict (ball z R), h y ≠ 0 :=
  holomorphic_ae_ne_of_convex ν isOpen_ball (convex_ball z R)
    (fun y hy => (hg y hy).differentiableAt (by norm_num)) hq hn

end Kahler
