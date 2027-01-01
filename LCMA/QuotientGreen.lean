module
public import LCMA.SmallQuotientBall
public import LCMA.RayGreen

/-! # Green identity with a source supported in an injectivity ball

The first integral is on the entire quotient. The Dirichlet pairing
is written in the injectivity chart, including the volume normalization.
In particular the weak identity applies to the constant test.
-/
@[expose] public section
noncomputable section
namespace LCMA.SmallQuotientBall
open MeasureTheory Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (Γ : AddSubgroup E) [IsClosed (Γ : Set E)]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)]
  (ν : Measure E) [ν.IsAddHaarMeasure] (μ : Measure (E ⧸ Γ)) [μ.IsAddHaarMeasure]
  {R : ℝ} {f a : ℝ → ℝ}
local notation "q" => (QuotientAddGroup.mk' Γ)
local notation "D" => ball (0 : E) R
local notation "B" => ball (0 : E ⧸ Γ) R

def dirichlet (Γ : AddSubgroup E) [MeasurableSpace (E ⧸ Γ)]
    (ν : Measure E) (μ : Measure (E ⧸ Γ)) (R : ℝ) (a : ℝ → ℝ) (ξ : E ⧸ Γ → ℝ) :=
  (μ (ball 0 R) / ν (ball 0 R)).toReal * ∫ y in ball 0 R,
    a ‖y‖ * fderiv ℝ (ξ ∘ QuotientAddGroup.mk' Γ) y (‖y‖⁻¹ • y) ∂ν

theorem green (hc : Chart Γ R) (hr : 0 < R) (me : Measurable f)
    (hf : IntegrableOn (fun x : E => f ‖x‖) D ν)
    (ha : IntegrableOn (fun x : E => a ‖x‖) D ν)
    (ray : ∀ v v' : ℝ → ℝ, (∀ r ∈ Icc 0 R, HasDerivAt v (v' r) r) →
      IntervalIntegrable v' volume 0 R →
      (∫ r in (0 : ℝ)..R, r ^ (Module.finrank ℝ E-1) * (2 * f r * v r + a r * v' r)) = 0)
    {ξ : E ⧸ Γ → ℝ} (ct : Continuous ξ) (sm : ContDiff ℝ 1 (ξ ∘ q)) :
    2 * (∫ x in B, f ‖x‖ * ξ x ∂μ) + dirichlet Γ ν μ R a ξ = 0 := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have test : Measurable (fun x : E ⧸ Γ => f ‖x‖ * ξ x) := by fun_prop
  have eq : (∫ x in B, f ‖x‖ * ξ x ∂μ) =
      (μ B / ν D).toReal * ∫ y in D, f ‖y‖ * (ξ ∘ q) y ∂ν := by
    rw [restrict_eq Γ ν μ hc hr,integral_smul_measure,
      integral_map hq.aemeasurable test.aestronglyMeasurable, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball ?_
    intro y hy
    rw [mem_ball,dist_zero_right] at hy
    change f ‖(y : E ⧸ Γ)‖ * ξ (q y) = _
    rw [hc y (by linarith)]
    rfl
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ct.continuousOn
  have left : IntegrableOn (fun y : E => 2 * f ‖y‖ * (ξ ∘ q) y) D ν :=
    (hf.const_mul 2).mul_bdd sm.continuous.aestronglyMeasurable (ae_of_all _ fun y => hC _ (mem_univ _))
  have right : IntegrableOn (fun y : E => a ‖y‖ * fderiv ℝ (ξ ∘ q) y (‖y‖⁻¹ • y)) D ν := by
    have hi := (RayGreen.pairing_integrable sm hf ha).sub left
    convert hi using 1
    ext x
    simp [RayGreen.pairing]
  have e := RayGreen.weak_ball sm hr hf ha ray
  unfold RayGreen.pairing at e
  rw [integral_add left right] at e
  simp_rw [mul_assoc] at e
  rw [integral_const_mul] at e
  unfold dirichlet
  rw [eq,mul_left_comm,← mul_add,e,mul_zero]

end LCMA.SmallQuotientBall
