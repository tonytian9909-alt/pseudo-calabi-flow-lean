module

public import PCF.Equation.Poisson.StaticPoisson
public import PCF.Equation.Poisson.CanonicalGauge
public import PCF.Linearization.Trajectory

/-! # A scalar formulation of the Cauchy problem

The equation below does not depend on a choice of projection or a heat
solver. Pressure and initial data lie in the strong space. At time zero
the derivative is taken in the weak space from the right.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set Metric

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- At each time the unprojected scalar equation and energy convention
determine the pressure. No time regularity of the witness is assumed. -/
def Evolves (u : ℝ → E) (I : Set ℝ) : Prop :=
  ContinuousOn u I ∧ MapsTo u I c.domain ∧
    ∀ t ∈ I, ∃ p : E,
      c.lap (u t) p = c.canonicalRicci (u t) - c.family.b.meanScalar ν • ι c.unit ∧
      (c.gauge ν).value (u t,p) = 0 ∧
      HasDerivWithinAt (fun s => ι (u s)) (c.canonicalLog (u t) - ι p) I t

variable (x₀ : X) (heat : c.FrozenHeat)

abbrev operator :=
  (c.poisson ν x₀ (c.solvable_of_heat ν heat)).evolution ι c.canonicalLog

theorem evolves_iff (u : ℝ → E) (I : Set ℝ) :
    c.Evolves ν u I ↔ (c.operator ν x₀ heat).Solution u I := by
  let sol := c.solvable_of_heat ν heat
  let P := c.poisson ν x₀ sol
  constructor
  · rintro ⟨cont,adm,e⟩
    refine ⟨cont,adm,fun t ht => ?_⟩
    obtain ⟨p,lap,gauge,d⟩ := e t ht
    rw [← (c.pressure_eq_iff ν x₀ sol (adm ht) p).mpr ⟨lap,gauge⟩] at d
    exact d
  · intro h
    refine ⟨h.cont,h.adm,fun t ht => ?_⟩
    obtain ⟨lap,gauge⟩ := (c.pressure_eq_iff ν x₀ sol (h.adm ht) (P.pressure (u t))).mp rfl
    exact ⟨_,lap,gauge,h.deriv t ht⟩

theorem cauchy : (c.operator ν x₀ heat).Theory := by
  let := c.completeStrong
  let := c.completeWeak
  exact (c.poisson ν x₀ (c.solvable_of_heat ν heat)).theory ι c.smooth_canonicalLog
    fun _ hu => heat.interval ν hu

include heat in
/-- The same lifespan works in an open ball of the initial point.
Uniqueness is against all scalar solutions on the closed interval. -/
theorem local_existence {a₀ : E} (ha : a₀ ∈ c.domain) :
    ∃ r : ℝ, 0 < r ∧ ∃ T : ℝ, 0 < T ∧
      ∀ b ∈ ball a₀ r, ∃ u : ℝ → E, u 0 = b ∧ c.Evolves ν u (Icc 0 T) ∧
        ∀ v, v 0 = b → c.Evolves ν v (Icc 0 T) → EqOn u v (Icc 0 T) := by
  let := c.completeStrong
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (c.cauchy ν x heat).ready
  obtain ⟨r,hr,T,hT,start⟩ := h.local_start ha
  refine ⟨r,hr,T,hT,fun b hb => ?_⟩
  obtain ⟨u,initial,sol⟩ := start b hb
  exact ⟨u,initial,(c.evolves_iff ν x heat _ _).mpr sol,fun v init sv =>
    h.unique sol ((c.evolves_iff ν x heat _ _).mp sv) (initial.trans init.symm)⟩

theorem dependence {T : ℝ} (ht : 0 < T) {u : ℝ → E} (sol : c.Evolves ν u (Icc 0 T)) :
    (c.operator ν x₀ heat).SmoothFamily T u := by
  let := c.completeStrong
  let := c.completeWeak
  exact (c.cauchy ν x₀ heat).dependence ht ((c.evolves_iff ν x₀ heat _ _).mp sol)

end PCF.Flow.CoverChart

