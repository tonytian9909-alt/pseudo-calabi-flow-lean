module

public import Kahler.FrameCurvature
public import Kahler.ChartKoszul

/-! # Ricci contraction of the Levi-Civita connection

Use commuting coordinate fields to extend three vectors locally. The trace is
taken over the tangent space itself. The chart formula follows from Koszul's
identity and the commutator calculation for a torsion-free connection.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]

open CovariantDerivative
variable [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]

variable {A B C : ∀ y : M, TangentSpace I y} {x : M}

theorem leviCivita_curvature_components (ha : MDiffAt (T% A) x)
    (hb : MDiffAt (T% B) x) (hc : ContMDiffAt I (I.prod 𝓘(ℝ,E)) 2 (T% C) x) :
    tangentSpaceCastModel I x (connectionCurvature I (leviCivitaConnection I M) A B C x) =
    curvatureEnd (christoffel (chartForm I x)) (extChartAt I x x)
      (tangentSpaceCastModel I x (B x)) (tangentSpaceCastModel I x (C x))
      (tangentSpaceCastModel I x (A x)) := by
  have hd := differentiableAt_christoffel
    ((eventually_mem_set.mpr (extChartAt_target_mem_nhds (I := I) x)).mono
      fun _ hz => chartForm_pos I hz) (contDiffAt_chartForm I (n := 2) x)
  exact connectionCurvature_components I (torsion_leviCivitaConnection_eq_zero I)
    (leviCivita_chartVector_const I x) hd ha hb hc

theorem leviCivita_curvature (x : M) (u v w : TangentSpace I x) :
    tangentSpaceCastModel I x (connectionCurvature I (leviCivitaConnection I M)
      (frameExtension I x u) (frameExtension I x v) (frameExtension I x w) x) =
    curvatureEnd (christoffel (chartForm I x)) (extChartAt I x x)
      (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w) (tangentSpaceCastModel I x u) := by
  have diff (t : TangentSpace I x) : MDiffAt (T% (frameExtension I x t)) x :=
    mdifferentiableAt_chartVector I (differentiableAt_const _)
  have reg : ContMDiffAt I (I.prod 𝓘(ℝ,E)) 2 (T% (frameExtension I x w)) x :=
    contMDiffAt_chartVector I contDiffAt_const
  have eq := leviCivita_curvature_components I (diff u) (diff v) reg
  rwa [frameExtension_self, frameExtension_self, frameExtension_self] at eq

def riemannEnd (x : M) (v w : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := connectionCurvature I (leviCivitaConnection I M)
    (frameExtension I x u) (frameExtension I x v) (frameExtension I x w) x
  map_add' u t := by
    apply (tangentSpaceCastModel I x).injective
    simp only [map_add, leviCivita_curvature]
  map_smul' c u := by
    apply (tangentSpaceCastModel I x).injective
    simp only [RingHom.id_apply, map_smul, leviCivita_curvature]

/-- Thus any two extensions of each vector compute the same value, with only
one derivative needed for the first two fields and two for the third. -/
theorem riemannEnd_apply (ha : MDiffAt (T% A) x) (hb : MDiffAt (T% B) x)
    (hc : ContMDiffAt I (I.prod 𝓘(ℝ,E)) 2 (T% C) x) :
    riemannEnd I x (B x) (C x) (A x) =
      connectionCurvature I (leviCivitaConnection I M) A B C x := by
  apply (tangentSpaceCastModel I x).injective
  rw [leviCivita_curvature_components I ha hb hc]
  exact leviCivita_curvature I x (A x) (B x) (C x)

def manifoldRicci (x : M) (v w : TangentSpace I x) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (riemannEnd I x v w)

theorem manifoldRicci_eq (x : M) (v w : TangentSpace I x) :
    manifoldRicci I x v w = ricciContraction (christoffel (chartForm I x)) (extChartAt I x x)
      (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w) := by
  rw [manifoldRicci, ← LinearMap.trace_conj' _ (tangentSpaceCastModel I x).toLinearEquiv,
    ricciContraction]
  congr 1
  apply LinearMap.ext
  intro u
  obtain ⟨a,rfl⟩ := (tangentSpaceCastModel I x).surjective u
  rw [LinearEquiv.conj_apply]
  change tangentSpaceCastModel I x (riemannEnd I x v w
    ((tangentSpaceCastModel I x).symm (tangentSpaceCastModel I x a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact leviCivita_curvature I x a v w

/-- Quadratic-form inequality on every tangent space of the manifold. -/
def ManifoldRicciLower (K : ℝ) : Prop :=
  ∀ x : M, ∀ v : TangentSpace I x, -K * ⟪v, v⟫ ≤ manifoldRicci I x v v

theorem manifoldRicciLower_of_chart {K : ℝ}
    (h : ∀ (x : M) (v : E), -K * chartForm I x (extChartAt I x x) v v ≤
      manifoldRicci I x ((tangentSpaceCastModel I x).symm v) ((tangentSpaceCastModel I x).symm v)) :
    ManifoldRicciLower (M := M) I K := by
  intro x v
  have low := h x (tangentSpaceCastModel I x v)
  rwa [chartForm_self, ContinuousLinearEquiv.symm_apply_apply] at low

end Kahler
