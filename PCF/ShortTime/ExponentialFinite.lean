module

public import PCF.ShortTime.ExponentialLocal
public import Kahler.Energy.CscK

/-! # Chen–Zheng, Theorem 5.2, on a prescribed interval

The equilibrium calculation uses only the background curvature.
No continuation estimates and no orthogonality are assumed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped Matrix.Norms.Operator ComplexOrder

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}

namespace CoverChart
variable {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F}
  (c : CoverChart H a ι) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem exponential_stationary (x₀ : X) (heat : c.FrozenHeat)
    (crit : c.family.b.ConstantScalar) : (c.exponentialOperator ν x₀ heat).velocity 0 = 0 := by
  obtain ⟨k,hk⟩ := crit
  have mean : c.family.b.meanScalar ν = k := by
    simp [ComplexCover.Potential.meanScalar,hk,integral_const,probReal_univ]
  have pressure : (c.exponentialOperator ν x₀ heat).P 0 = 0 := by
    apply (c.exponential_pressure_iff ν x₀ (c.solvable_of_heat ν heat) c.zero_domain 0).mpr
    refine ⟨?_,by simp [integral_const,probReal_univ]⟩
    rw [map_zero,eq_comm,sub_eq_zero]
    apply c.site_ext
    intro s
    rw [c.ricci_chart c.zero_domain, c.metric_affine,map_zero,add_zero,map_smul,
      c.ev_unit,smul_eq_mul,mul_one,mean]
    exact (c.family.b.traceRicci_chart c.family.b s.2.property).symm.trans (hk _)
  rw [PCF.ParabolicTheory.Operator.velocity,pressure,map_zero,sub_zero]
  change c.canonicalLog 0 = 0
  apply c.site_ext
  intro s
  rw [c.log_chart c.zero_domain, c.metric_affine, map_zero, add_zero, sub_self, map_zero]

/-- The radius and constant are selected before the perturbation.
The estimate controls both parts of the solution norm, including
the one-sided derivatives at the two ends of the time interval. -/
theorem exponential_finite (heat : c.FrozenHeat) (crit : c.family.b.ConstantScalar)
    {T : ℝ} (ht : 0 < T) :
    ∃ ε > 0, ε ≤ 1 / T ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, ‖z‖ ≤ ε →
      ∃ u, u 0 = z ∧ c.ExponentialEvolves ν u (Icc 0 T) ∧
        (∀ v, v 0 = z → c.ExponentialEvolves ν v (Icc 0 T) → EqOn u v (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, ∃ w : F, HasDerivWithinAt (fun s => ι (u s)) w (Icc 0 T) t ∧
          ‖u t‖ + ‖w‖ ≤ C * ‖z‖ := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨ε,he,small,C,hC,start⟩ := (c.exponential_cauchy ν x heat).finite c.zero_domain
    (c.exponential_stationary ν x heat crit) ht
  refine ⟨ε,he,small,C,hC,fun z hz => ?_⟩
  obtain ⟨u,init,sol,uniq,bound⟩ := start z (by rwa [sub_zero])
  refine ⟨u,init,(c.exponentialEvolves_iff ν x heat _ _).mpr sol,
    fun v hv r => uniq v hv ((c.exponentialEvolves_iff ν x heat _ _).mp r),fun t h => ?_⟩
  exact ⟨_,sol.deriv t h,by simpa only [sub_zero] using bound t h⟩

end CoverChart
end PCF.Flow
