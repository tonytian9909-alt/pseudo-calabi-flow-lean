module

public import Kahler.ChartFrame
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Kahler.CurvatureCancellation
public import Kahler.ChartComponents
import Mathlib.Tactic.NormNum

/-! # The commutator of a torsion-free connection in local coordinates

The connection law on constant fields determines the derivative of every
local field via the Lie bracket. In the commutator the field derivatives
then cancel. No inner product is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

open CovariantDerivative
variable [IsManifold I 2 M] [FiniteDimensional ℝ E]
  {D : CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M}

def connectionCurvature (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : ∀ y : M, TangentSpace I y) (x : M) : TangentSpace I x :=
  D (fun y => D Z y (Y y)) x (X x) - D (fun y => D Z y (X y)) x (Y x) -
    D Z x (VectorField.mlieBracket I X Y x)

variable {Γ : E → E →L[ℝ] E →L[ℝ] E}

/-- Constant fields have the stated coefficients at y in the chart about x. -/
def HasChartCoefficientsAt (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : M) : Prop :=
  ∀ v w : E, D (chartVector I x (fun _ => w)) y (chartVector I x (fun _ => v) y) =
    chartVector I x (fun z => Γ z v w) y

variable {y : M} {V : E → E}

theorem HasChartCoefficientsAt.apply (hy : y ∈ (extChartAt I x).source)
    (tors : D.torsion = 0) (coef : HasChartCoefficientsAt I D x Γ y)
    (dv : DifferentiableAt ℝ V (extChartAt I x y)) (U : E → E) :
    D (chartVector I x V) y (chartVector I x U y) =
      chartVector I x (modelDerivative Γ U V) y := by
  let z := extChartAt I x y
  let u := U z
  let v := V z
  have coord (F : E → E) : chartVector I x F y = chartVector I x (fun _ => F z) y := rfl
  have const := coef u v
  have du := mdifferentiableAt_const_chartVector I hy u
  have tr := (torsion_eq_zero_iff _).mp tors du (mdifferentiableAt_chartVector_of_mem I hy dv)
  have sym := (torsion_eq_zero_iff _).mp tors du (mdifferentiableAt_const_chartVector I hy v)
  rw [const_chartVector_bracket I hy, sub_eq_zero] at sym
  rw [chartVector_bracket_of_mem I hy (differentiableAt_const u) dv, coord V, ← sym, const] at tr
  rw [coord U, sub_eq_iff_eq_add.mp tr]
  have br : VectorField.lieBracket ℝ (fun _ => u) V = fun t => fderiv ℝ V t u := by
    ext t
    simp [VectorField.lieBracket]
  rw [br]
  exact (VectorField.mpullback_add_apply (I := I) (I' := 𝓘(ℝ,E))
    (f := extChartAt I x) (V := fun t => fderiv ℝ V t u)
    (V₁ := fun t => Γ t u v) (x := y)).symm

variable {B C : ∀ y : M, TangentSpace I y}

/-- Compute the derivative of a section from any local representative. -/
theorem HasChartCoefficientsAt.of_germ (h : ∀ᶠ t in 𝓝 y, chartVector I x V t = B t)
    (hy : y ∈ (extChartAt I x).source)
    (tors : D.torsion = 0) (coef : HasChartCoefficientsAt I D x Γ y)
    (dv : DifferentiableAt ℝ V (extChartAt I x y)) (U : E → E) :
    D B y (chartVector I x U y) =
      chartVector I x (modelDerivative Γ U V) y := by
  have dd := mdifferentiableAt_chartVector_of_mem I hy dv
  have dB : MDiffAt (T% B) y :=
    dd.congr_of_eventuallyEq (h.mono fun _ he => by simp only [he])
  have eq := D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    dd dB univ_mem h
  rw [← eq, HasChartCoefficientsAt.apply I hy tors coef dv]

variable [I.Boundaryless]

theorem covariant_components (tors : D.torsion = 0)
    (coeff : ∀ᶠ y in 𝓝 x, HasChartCoefficientsAt I D x Γ y)
    (hc : ContMDiffAt I (I.prod 𝓘(ℝ,E)) 2 (T% C) x) (B : ∀ y : M, TangentSpace I y) :
    ∀ᶠ y in 𝓝 x, chartVector I x (modelDerivative Γ
      (chartComponents I x B) (chartComponents I x C)) y = D C y (B y) := by
  have near := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).continuousAt
  have dc := (contDiffAt_chartComponents I hc).eventually (by simp)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, coeff, near.eventually dc,
    (chartVector_components I x C).eventually_nhds, chartVector_components I x B]
      with y hy dy cy germ by'
  rw [← by', HasChartCoefficientsAt.of_germ I germ hy tors dy
    (cy.differentiableAt (by norm_num))]

variable {A : ∀ y : M, TangentSpace I y}

theorem connectionCurvature_components (tors : D.torsion = 0)
    (coeff : ∀ᶠ y in 𝓝 x, HasChartCoefficientsAt I D x Γ y)
    (hd : DifferentiableAt ℝ Γ (extChartAt I x x))
    (ha : MDiffAt (T% A) x)
    (hb : MDiffAt (T% B) x) (hc : ContMDiffAt I (I.prod 𝓘(ℝ,E)) 2 (T% C) x) :
    tangentSpaceCastModel I x (connectionCurvature I D A B C x) =
    curvatureEnd Γ (extChartAt I x x)
      (tangentSpaceCastModel I x (B x)) (tangentSpaceCastModel I x (C x))
      (tangentSpaceCastModel I x (A x)) := by
  have da := differentiableAt_chartComponents I ha
  have db := differentiableAt_chartComponents I hb
  have dc := contDiffAt_chartComponents I hc
  have src := mem_extChartAt_source (I := I) x
  have coef := coeff.self_of_nhds
  have br : VectorField.mlieBracket I (chartVector I x (chartComponents I x A))
      (chartVector I x (chartComponents I x B)) x = VectorField.mlieBracket I A B x :=
    Filter.EventuallyEq.mlieBracket_vectorField_eq (chartVector_components I x A)
      (chartVector_components I x B)
  rw [chartVector_bracket_of_mem I src da db] at br
  have eq := modelCurvature_eq hd da db dc
  rw [chartComponents_self, chartComponents_self, chartComponents_self] at eq
  rw [connectionCurvature, ← br, ← (chartVector_components I x A).self_of_nhds,
    ← (chartVector_components I x B).self_of_nhds,
    HasChartCoefficientsAt.of_germ I (covariant_components I tors coeff hc B) src tors coef
      (differentiableAt_modelDerivative hd db dc),
    HasChartCoefficientsAt.of_germ I (covariant_components I tors coeff hc A) src tors coef
      (differentiableAt_modelDerivative hd da dc),
    HasChartCoefficientsAt.of_germ I (chartVector_components I x C) src tors coef
      (dc.differentiableAt (by norm_num)), map_sub, map_sub, chartVector_self, chartVector_self,
    chartVector_self, (chartVector_components I x B).self_of_nhds,
    (chartVector_components I x A).self_of_nhds]
  exact eq

end Kahler
