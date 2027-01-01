module

public import Kahler.Pluripotential.ContactWedgeIntegral
public import Kahler.DistributionLaplacian
public import Kahler.Pluripotential.ContactRestriction
public import Kahler.HolomorphicAtlas
public import Kahler.ClosedForm

/-! # Di Nezza–Trapani in the volume units of a Kähler cover

Theorem 1 of *Monge–Ampère measures on contact sets*, p. 1339.
Take ω = θ Kähler, continuous potentials and C² obstacles. The
distributional Laplacian hypothesis on p. 1341 is verified by testing.
The right side integrates the signed coefficient of the full top power
in real coordinates. No positive part or Haar factor enters the reference.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}

/-- External restriction formula, read on each chart. The obstacle
need only dominate u. The formula makes no claim about the mass of
the complement of the coincidence set. -/
def DiNezzaTrapani (b : a.Potential) : Prop :=
  letI := a.realAtlas
  CompactSpace M → ConnectedSpace M → BorelSpace M → Finite κ →
  IsManifold 𝓘(ℂ, ι → ℂ) ∞ M → 0 < Fintype.card ι → (Form.metric b).IsKahler →
  ∀ (f u : M → ℝ) (μ : Measure M),
    a.Twice f → b.BoundedWeakLaplacian f →
    b.IsNonPluripolar u μ → u ≤ f → ∀ (i : κ) (S : Set M), MeasurableSet S →
      (μ.restrict {x | u x = f x}).real (S ∩ (a.e i).target) =
        ∫ y in (a.e i).source ∩ (a.e i) ⁻¹' (S ∩ {x | u x = f x}),
          topWedgeDensity (a.testForm b.metric f i y)

variable [Fintype κ] [CompactSpace M] [ConnectedSpace M]

theorem DiNezzaTrapani.restrict_wedge (ref : b.DiNezzaTrapani)
    (hn : 0 < Fintype.card ι) (hb : b.Smooth) {f u : M → ℝ} {μ : Measure M}
    (hf : a.Twice f) (prod : b.IsNonPluripolar u μ) (le : u ≤ f) :
    μ.restrict {x | u x = f x} = a.wedgeMeasure (a.testForm b.metric f) {x | u x = f x} := by
  let := prod.finite
  apply (prod.psh.contact_wedge_iff_integral hf le).mpr
  exact ref inferInstance inferInstance inferInstance inferInstance a.complexAtlas_smooth hn
    (Form.locallyKahler_metric hb).isKahler f u μ hf
    (b.boundedWeakLaplacian_of_bound hf (b.bounded_laplacian_of_twice hf)) prod le

/-- The same finite, positive scalar converts the unknown weak limit
and the C² obstacle. Its cancellation precedes every change of reference
class or probability normalization. -/
theorem DiNezzaTrapani.contactRestriction
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] (ref : b.DiNezzaTrapani)
    (hn : 0 < Fintype.card ι) (hb : b.Smooth) (solve : b.AffineMA) :
    b.ContactRestriction ν := by
  obtain ⟨c,hc,fin,scale⟩ := a.exists_wedgeScale ν
  intro f u hf hu le
  have prod := solve.nonPluripolar hb hu fin scale.metric
  have eq := ref.restrict_wedge hn hb hf prod le
  have hD := (isClosed_eq hu.continuous (a.continuous_test hf)).measurableSet
  rw [Measure.restrict_smul, scale b _ hD (hu.upperTest.contact_pos hf le)] at eq
  have same := congrArg (c⁻¹ • ·) eq
  rwa [smul_smul, smul_smul, ENNReal.inv_mul_cancel hc.ne' fin, one_smul, one_smul] at same

end Kahler.ComplexCover.Potential
