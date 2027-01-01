module

public import Kahler.ChartCompatibility
public import Mathlib.LinearAlgebra.Trace

/-! # Recovering the connection correction in coordinates

Torsion freeness converts differentiation of a frame vector along V
into differentiation of V along a frame vector minus its ordinary
derivative. This avoids differentiating a matrix of Christoffel symbols.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

open CovariantDerivative

def chartEndomorphism (x : M) (L : TangentSpace I x →L[ℝ] TangentSpace I x) : E →L[ℝ] E :=
  let e := tangentSpaceCastModel I x
  e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)

theorem trace_chartEndomorphism (x : M) (L : TangentSpace I x →L[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ E (chartEndomorphism I x L).toLinearMap =
      LinearMap.trace ℝ (TangentSpace I x) L.toLinearMap :=
  LinearMap.trace_conj' _ (tangentSpaceCastModel I x).toLinearEquiv

variable [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M} {V : E → E}

/-- The linear operator remaining after subtracting the ordinary derivative. -/
theorem chartConnection_correction (ht : cov.torsion = 0)
    (hv : DifferentiableAt ℝ V (extChartAt I x x)) (u : E) :
    (chartEndomorphism I x (cov (chartVector I x V) x) - fderiv ℝ V (extChartAt I x x)) u =
      tangentSpaceCastModel I x (cov (chartVector I x (fun _ => u)) x (chartVector I x V x)) := by
  have h := (torsion_eq_zero_iff cov).mp ht
    (mdifferentiableAt_chartVector I (x := x) (differentiableAt_const u))
    (mdifferentiableAt_chartVector I hv)
  have tr := congrArg (tangentSpaceCastModel I x) h
  rw [map_sub, chartVector_bracket] at tr
  have eu : (tangentSpaceCastModel I x).symm u = chartVector I x (fun _ => u) x :=
    (tangentSpaceCastModel I x).symm_apply_eq.mpr (chartVector_self I x (fun _ => u)).symm
  change tangentSpaceCastModel I x
    (cov (chartVector I x V) x ((tangentSpaceCastModel I x).symm u)) - _ = _
  rw [eu]
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp tr)

variable [g : RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

theorem chartForm_variation (hc : cov.IsLeviCivitaConnection)
    (hv : DifferentiableAt ℝ V (extChartAt I x x)) :
    let z := extChartAt I x x
    let A := chartEndomorphism I x (cov (chartVector I x V) x) - fderiv ℝ V z
    ∀ u w, fderiv ℝ (chartForm I x) z (V z) u w =
      chartForm I x z (A u) w + chartForm I x z u (A w) := by
  intro z A u w
  dsimp only [A,z]
  rw [chartConnection_correction I hc.torsion hv, chartConnection_correction I hc.torsion hv]
  have eq := chartForm_compatible I hc.isMetricCompatible x V u w
  rw [← chartForm_self I, ← chartForm_self I, chartVector_self, chartVector_self] at eq
  exact eq

end Kahler
