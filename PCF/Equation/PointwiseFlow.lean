module

public import PCF.Equation.PressureEvolution
public import PCF.Equation.Poisson.CanonicalTransport
public import Kahler.RechartNormalization

/-! # The scalar pseudo-Calabi equation on a represented time slice

The signs are those of Chen–Zheng (3.5)–(3.6). We use the energy gauge
instead of (3.7), so that the moving mean of the velocity vanishes.
The equation includes a one-sided time derivative at a closed endpoint.
It uses only a represented slice and a twice differentiable pressure.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

section Scalar
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- The unprojected equation in the Aubin–Mabuchi energy gauge. -/
def ScalarFlowAt (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (φ : ℝ → X → ℝ) (t : ℝ) (I : Set ℝ) : Prop :=
  ∃ u : a.Potential, b.Represents u (φ t) ∧ ∃ Q : X → ℝ, a.Twice Q ∧
    (∀ x, u.laplacian Q x = (b.frame u x).traceRicci - b.meanScalar ν) ∧
    (∫ x, Q x - b.ratio u x ∂u.probability ν) = 0 ∧
    ∀ x, HasDerivWithinAt (fun s => φ s x) (b.ratio u x - Q x) I t

theorem ScalarFlowAt.rechart_iff {J : Type*} [Fintype J]
    (r : a.Rechart J) (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (φ : ℝ → X → ℝ) (t : ℝ) (I : Set ℝ) :
    ScalarFlowAt (r.pull b) ν φ t I ↔ ScalarFlowAt b ν φ t I := by
  constructor
  · rintro ⟨v,q,Q,tw,eq,mean,vel⟩
    obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨v,q⟩
    have z := q.zero_of_same (r.represents p)
    have reg := r.twice_iff.mp tw
    simp only [z.laplacian_eq_of_zero, z.traceRicci_eq_of_zero, z.ratio_eq_of_zero,
      z.probability_eq_of_zero, r.laplacian u reg, r.traceRicci, r.meanScalar,
      r.ratio, r.probability] at eq mean vel
    exact ⟨u,p,Q,reg,eq,mean,vel⟩
  · rintro ⟨u,p,Q,tw,eq,mean,vel⟩
    refine ⟨_,r.represents p,Q,r.twice tw,?_⟩
    simp only [r.laplacian u tw, r.traceRicci, r.meanScalar, r.ratio, r.probability]
    exact ⟨eq,mean,vel⟩

end Scalar

namespace CoverChart.Evolves
variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} {c : CoverChart H a ι}
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {u : ℝ → E} {I : Set ℝ} {t : ℝ}
  (h : c.Evolves ν u I)

include h

theorem scalarFlowAt_of_represents (ht : t ∈ I) {g : a.Potential}
    (rep : c.family.b.Represents g (fun x => c.ev x (ι (u t)))) :
    ScalarFlowAt c.family.b ν (fun s x => c.ev x (ι (u s))) t I := by
  have hu := h.2.1 ht
  obtain ⟨p,eq,mean,vel⟩ := h.2.2 t ht
  have log (x : X) : c.ev x (c.canonicalLog (u t)) = c.family.b.ratio g x :=
    (c.canonicalLog_apply hu x).trans (congrFun rep.relativeDensity_eq_ratio x)
  refine ⟨g,rep,c.scalar (ι p),c.coordinates.regular p,fun x => ?_,?_,fun x => ?_⟩
  · rw [← c.lap_represents hu rep, eq, map_sub, c.canonicalRicci_represents hu rep,
      map_smul, c.ev_unit, smul_eq_mul, mul_one]
  · rw [c.gauge_value ν hu, c.integral_represents ν hu rep] at mean
    simpa only [map_sub, sub_apply, c.scalar_apply, log] using mean
  · have d := (c.ev x).hasFDerivAt.comp_hasDerivWithinAt t vel
    rw [map_sub, log] at d
    exact d

/-- Four spatial derivatives at the given time suffice, with no smoothness
assumption on nearby time slices. -/
theorem scalarFlowAt (ht : t ∈ I)
    (reg : ∀ i, ContDiffOn ℝ 4 ((fun x => c.ev x (ι (u t))) ∘ a.e i) (a.e i).source) :
    ScalarFlowAt c.family.b ν (fun s x => c.ev x (ι (u s))) t I := by
  obtain ⟨g,rep⟩ := c.family.b.admissible_iff.mpr ⟨reg,h.2.1 ht⟩
  exact h.scalarFlowAt_of_represents ht rep

end CoverChart.Evolves
end PCF.Flow
