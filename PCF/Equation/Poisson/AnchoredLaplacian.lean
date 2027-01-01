module

public import PCF.Equation.Poisson.CanonicalProjection
public import Kahler.HolderSpaces.LittleCompact

/-! # A rank-one correction for the elliptic continuity method

The auxiliary operator acts between the original two Banach spaces.
It has trivial kernel, and solving it on functions of moving mean zero
solves the unmodified equation. The correction never enters the flow.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler Set MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

theorem zero_domain : (0 : E) ∈ c.domain := by
  apply (c.domain_iff _).mpr
  intro s
  rw [c.metric_affine, map_zero, add_zero]
  exact c.family.b.positive _ _ s.2.property

theorem convex_domain : Convex ℝ c.domain := by
  rw [convex_iff_openSegment_subset]
  rintro u hu v hv _ ⟨r,t,hr,ht,he,rfl⟩
  apply (c.domain_iff _).mpr
  intro s
  have e : c.metric s (r • u + t • v) = r • c.metric s u + t • c.metric s v := by
    simp only [c.metric_affine, map_add, map_smul, smul_add]
    rw [add_add_add_comm (r • _), ← add_smul, he, one_smul]
  rw [e]
  exact (((c.domain_iff _).mp hu s).smul hr).add (((c.domain_iff _).mp hv s).smul ht)

/-- Pin one value to determine the constant in the domain, then insert
that value into the missing constant direction in the target. -/
def anchored (x₀ : X) (u : E) : E →L[ℝ] F :=
  c.lap u + ((c.ev x₀).comp ι).smulRight (ι c.unit)

theorem anchored_apply (x₀ : X) (u v : E) :
    c.anchored x₀ u v = c.lap u v + c.ev x₀ (ι v) • ι c.unit := rfl

theorem continuous_anchored (x₀ : X) : ContinuousOn (c.anchored x₀) c.domain :=
  c.smooth_lap.continuousOn.add continuousOn_const


variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (x₀ : X) {u : E}

theorem mean_anchored (hu : u ∈ c.domain) (v : E) :
    c.integralAt ν u (c.scalar (c.anchored x₀ u v)) = c.ev x₀ (ι v) := by
  let := c.completeStrong
  rw [c.anchored_apply, map_add, map_smul, c.scalar_unit, map_add, c.integral_lap ν hu,
    map_smul, c.integral_one ν hu, smul_eq_mul, mul_one, zero_add]

include ν in
theorem injective_anchored (hu : u ∈ c.domain) : Function.Injective (c.anchored x₀ u) := by
  let := c.completeStrong
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hz := (c.mean_anchored ν x₀ hu v).symm
  rw [hv, map_zero, map_zero] at hz
  rw [c.anchored_apply, hz, zero_smul, add_zero] at hv
  obtain ⟨k,hk⟩ := c.lap_kernel ν hu v 0 (by rw [zero_smul, hv])
  rw [hk,map_smul,map_smul,c.ev_unit,smul_eq_mul,mul_one] at hz
  rw [hk,hz,zero_smul]

theorem solvableAt_of_anchored (hu : u ∈ c.domain) (onto : Function.Surjective (c.anchored x₀ u)) :
    c.SolvableAt ν u := by
  intro f hf
  obtain ⟨v,rfl⟩ := onto f
  rw [c.mean_anchored ν x₀ hu] at hf
  exact ⟨v, by rw [c.anchored_apply, hf, zero_smul, add_zero]⟩

end PCF.Flow.CoverChart

