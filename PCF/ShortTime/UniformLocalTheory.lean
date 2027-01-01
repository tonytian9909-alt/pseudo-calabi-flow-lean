module

public import PCF.ShortTime.LocalCauchy
public import PCF.Continuation.NormalizedCriterion
public import PCF.CkAlphaEstimate.HigherAtlas
public import Kahler.CompactEllipticity

/-! # Uniform starts and higher estimates for the normalized equation -/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Set Kahler MeasureTheory PCF.ParabolicTheory.Higher
open scoped ComplexOrder

/-- One may measure the initial data in a stronger space than the one
used by the short-time theory. Only the lower bound on F is used here.
Each test uses its own positive background determinant. -/
theorem ParabolicTheory.Realization.enclosed {H X E F V S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Model H X} {G : PCF.ParabolicTheory.Operator E F}
    (r : ParabolicTheory.Realization m G) (N : ContinuationEstimates.Norms H m.n)
    (j : V →ₗ[ℝ] E) (compact : IsCompactOperator j)
    (strong : ∀ A, ∃ R : ℝ, ∀ h, N.potential N.α h ≤ A → ∃ v, ‖v‖ ≤ R ∧ j v = r.coord h)
    (g : S → E → Matrix (Fin m.n) (Fin m.n) ℂ) (cont : ∀ x, Continuous (g x))
    (pos : ∀ u, u ∈ G.U ↔ ∀ x, (g x u).PosDef)
    (point : S → X) (weight : S → ℝ) (hw : ∀ x, 0 < weight x)
    (det : ∀ h x, (g x (r.coord h)).det.re = Real.exp (m.F h (point x)) * weight x) : r.Enclosed N := by
  intro B A
  obtain ⟨R,bound⟩ := strong A
  obtain ⟨K,hK,positive,inside⟩ :=
    compact_positive j compact g cont (fun x => Real.exp (-B) * weight x)
      (fun x => mul_pos (Real.exp_pos _) (hw x)) R
  refine ⟨K,hK,fun u hu => (pos u).mpr (positive u hu),fun h hf ha => ?_⟩
  obtain ⟨v,hv,e⟩ := bound h ha
  rw [← e]
  apply inside v hv
  · rw [e]
    exact (pos _).mp (r.adm h)
  · intro x
    rw [e, det]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hf (point x))).1)
      (hw x).le

namespace Model.InCharts

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M] [Fintype κ]

/-- Use precisely the same model, cover, pressure equation and two
moving functional inequalities as in `InCharts.gradientEstimates`. -/
theorem higher (d : m.InCharts a) (o : M) (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]
    (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
    (hs : UniformMovingSobolev m.n (d.b.energyFamily a.cutoffs ν))
    {N : ContinuationEstimates.Norms H m.n} {size : ℕ → H → ℝ} {e : H → ℝ}
    (charts : ChartNorms d.family N size e)
    (ell : Elliptic m.n N.α) (par : Parabolic m.n N.α) :
    ContinuationEstimates.Higher m.criterionEquation N size e := by
  have h := charts.higher d.pressure_one m.Rbar o a.cutoffs ν hp hs ell par
  have eq : d.family.F = m.F := funext d.density
  constructor
  · intro B A L ε hl he k
    obtain ⟨K,estimate⟩ := h.interiorSmoothing B A L ε hl he k
    refine ⟨K,fun φ I sol s sub hf hu => estimate φ I (d.solves sol) s sub ?_ hu⟩
    change ∀ t ∈ Ico s (s+L), ∀ x, |d.family.F (φ t) x| ≤ B
    rw [eq]
    exact hf
  · intro B A
    obtain ⟨D,estimate⟩ := h.determinant B A
    refine ⟨D,fun z hf => estimate z ?_⟩
    change ∀ x, |d.family.F z x| ≤ B
    rw [eq]
    exact hf

end Model.InCharts
end PCF.Flow
