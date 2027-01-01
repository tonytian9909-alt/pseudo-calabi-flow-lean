module

public import PCF.Equation.Poisson.CanonicalProjection
public import Kahler.Energy.CoverMabuchi

/-! # Recovering the scalar pressure equation

The moving mean of the Ricci source extends from realized potentials
to the entire admissible set. The mean identifies the discarded constant
in the projected equation, so the normalized pressure is independent of
the point used to choose representatives.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {u : E}

theorem integral_ricci (hu : u ∈ c.domain) :
    c.integralAt ν u (c.scalar (c.canonicalRicci u)) = c.family.b.meanScalar ν := by
  let := c.completeStrong
  have ct : ContinuousOn (fun w => c.integralAt ν w (c.scalar (c.canonicalRicci w))) c.domain :=
    (c.continuous_integralAt ν).clm_apply
      (c.scalar.continuous.comp_continuousOn c.smooth_canonicalRicci.continuousOn)
  apply ((ct _ hu).mono (show c.realized ⊆ c.domain from fun _ h => h.1)).eq_const_of_mem_closure
    (c.dense_realized hu)
  rintro w ⟨hw,g,rep⟩
  rw [c.integral_represents ν hw rep]
  simp_rw [scalar_apply, c.canonicalRicci_represents hw rep]
  exact rep.mean_traceRicci c.coordinates.pieces ν c.background

theorem pressure_lap (x₀ : X) (sol : c.Solvable ν) (hu : u ∈ c.domain) :
    c.lap u ((c.poisson ν x₀ sol).pressure u) =
      c.canonicalRicci u - c.family.b.meanScalar ν • ι c.unit := by
  let P := c.poisson ν x₀ sol
  have lap : c.projectedLap x₀ u (P.pressure u) = c.proj x₀ (c.canonicalRicci u) :=
    sub_eq_zero.mp (congrArg Prod.fst (P.equation hu))
  have e := c.movingSplit_symm_proj ν x₀ hu (c.canonicalRicci u)
  rw [c.integral_ricci ν hu, ← lap, ← c.movingSplit_lap ν x₀ hu,
    ContinuousLinearEquiv.symm_apply_apply] at e
  exact e

/-- Characterize the pressure solely by the scalar equation and energy gauge. -/
theorem pressure_eq_iff (x₀ : X) (sol : c.Solvable ν) (hu : u ∈ c.domain) (v : E) :
    (c.poisson ν x₀ sol).pressure u = v ↔
      c.lap u v = c.canonicalRicci u - c.family.b.meanScalar ν • ι c.unit ∧
      (c.gauge ν).value (u,v) = 0 := by
  let P := c.poisson ν x₀ sol
  constructor
  · rintro rfl
    exact ⟨c.pressure_lap ν x₀ sol hu, congrArg Prod.snd (P.equation hu)⟩
  · rintro ⟨he,hg⟩
    apply (P.solvable hu).unique (P.equation hu)
    refine Prod.ext (sub_eq_zero.mpr ?_) hg
    change c.proj x₀ (c.lap u v) = c.proj x₀ (c.canonicalRicci u)
    rw [he, map_sub, proj, ConstantSplitting.projection_smul, sub_zero]

theorem pressure_anchor (x₀ x₁ : X) (sol : c.Solvable ν) :
    (c.poisson ν x₀ sol).pressure = (c.poisson ν x₁ sol).pressure := by
  funext u
  by_cases hu : u ∈ c.domain
  · rw [c.pressure_eq_iff ν x₀ sol hu, ← c.pressure_eq_iff ν x₁ sol hu]
  · have outside (x : X) : (c.poisson ν x sol).pressure u = 0 := by
      rw [PCF.ParabolicTheory.PoissonFamily.pressure,
        dite_eq_right (show u ∉ (c.poisson ν x sol).U from hu)]
    exact (outside x₀).trans (outside x₁).symm

end PCF.Flow.CoverChart
