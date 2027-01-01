module

public import Kahler.Dbar.WeightedPointExtension
public import Kahler.Dbar.ExtensionSlice
public import Kahler.Pluripotential.ExtensionPSH

/-! # Point extension in holomorphic coordinates

The section theorem uses the Euclidean norm and its real Lebesgue measure.
Our chart uses the sup norm on functions, but measures diameter after applying
`WithLp.toLp 2`. Transport the measure first, dilate by the diameter, and only
then change the Haar unit. All costs are fixed before choosing the domain.
-/

public section
namespace Kahler
open MeasureTheory KahlerExtension
open scoped ContDiff

theorem PSHDomain.preimage_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} (dom : PSHDomain U)
    (e : F ≃L[ℂ] E) : PSHDomain (e ⁻¹' U) := by
  obtain ⟨ρ, reg, psh, compact⟩ := dom.exhaustion
  exact ⟨dom.isOpen.preimage e.continuous,
    e.toHomeomorph.isConnected_preimage.mpr dom.isConnected,
    ρ ∘ e, reg.comp (e.contDiff.restrict_scalars ℝ).contDiffOn (fun _ hz => hz),
    psh.comp_clm e.toContinuousLinearMap e.injective,
    fun c => e.toHomeomorph.isCompact_preimage.mpr (compact c)⟩

variable {ι : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)
local notation "E" => EuclideanSpace ℂ ι

/-- In the pushforward of Euclidean volume the coordinate change costs
nothing. The constant is the hyperplane cost to the complex dimension. -/
theorem pointExtension_chart :
    PointExtensionBound ((complexVolume E).map WithLp.ofLp) 1
      ((regularHyperplaneConstant : ℝ) ^ Fintype.card ι) := by
  let e : E ≃L[ℂ] W := PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)
  intro U dom diam Φ psh q hq
  let V := e ⁻¹' U
  have distV : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ 1 :=
    fun x hx y hy => diam (e x) hx (e y) hy
  have bounded : Bornology.IsBounded V :=
    Metric.isBounded_iff.mpr ⟨1, fun x hx y hy => distV x hx y hy⟩
  have hV := (dom.preimage_equiv e).toExtension
  have weight := psh.comp_clm e.toContinuousLinearMap e.injective
  have hq' : e.symm q ∈ V := by
    change e (e.symm q) ∈ U
    rwa [e.apply_symm_apply]
  obtain ⟨g, hol, val, int, cap⟩ := pointExtension_unit (Φ := Φ ∘ e) hV bounded
    (Metric.diam_le_of_forall_dist_le zero_le_one distV) weight.cont
    (weight.toExtension hV.isOpen) hq'
  have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨g ∘ e.symm, fun z hz => ?_, val, ?_, ?_⟩
  · exact (hol _ (show e.symm z ∈ V by
      change e (e.symm z) ∈ U
      rwa [e.apply_symm_apply])).comp (e.symm.analyticAt z)
  · exact emb.integrableOn_map_iff.mpr int
  · refine (emb.setIntegral_map (μ := complexVolume E)
      (fun z => ‖g (e.symm z)‖ ^ 2 * Real.exp (-Φ z)) U).trans_le ?_
    simpa only [Function.comp_apply, e.apply_symm_apply, e.symm_apply_apply,
      finrank_euclideanSpace] using cap

local instance : ((complexVolume E).map WithLp.ofLp).IsAddHaarMeasure :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).isAddHaarMeasure_map (complexVolume E)

/-- The diameter is Euclidean. If the volume unit is multiplied by `a`,
the cost is multiplied by `a`, with no additional coordinate factor. -/
theorem pointExtension_scaled (a : NNReal) {D : ℝ} (hd : 0 < D) :
    PointExtensionBound (a • (complexVolume E).map WithLp.ofLp) D
      ((a : ℝ) * (D ^ (2 * Fintype.card ι) * (16 * Real.pi) ^ Fintype.card ι)) := by
  simpa [regularHyperplaneConstant, Real.pi_pos.le] using
    ((pointExtension_chart (ι := ι)).dilate hd).smul a

/-- Point extension for every fixed Haar unit, with no flow hypothesis. -/
theorem ComplexCover.pointL2 [DecidableEq ι] (ν : Measure W) [ν.IsAddHaarMeasure] :
    ComplexCover.PointL2 ν := by
  have pos : 0 < (regularHyperplaneConstant : ℝ) :=
    NNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one one_le_regularHyperplaneConstant)
  exact (pointExtension_chart.pointL2 (pow_pos pos _)).changeHaar ν

end Kahler
