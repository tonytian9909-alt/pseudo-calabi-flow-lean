module

public import Kahler.InducedMetric
public import Kahler.HessianTrace
public import Kahler.IntrinsicRicci

/-! # Traces on a domain with a metric extending across the boundary

Use the differential of a full-dimensional embedding to restrict the
ambient covariant derivatives. The trace is taken on the domain tangent
space. This uses the convention of computing derivatives by extension
and does not require a separate connection on the boundary hypersurface.
-/
@[expose] public section
noncomputable section
namespace Kahler.Domain
open Bundle
open scoped Manifold RealInnerProductSpace

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] (I : ModelWithCorners ℝ E H)
  (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] (f : M → N)
  (full : ∀ x, Function.Bijective (mfderiv I J f x))

/-- Pull an endomorphism back to the tangent space of the domain. -/
def restrictEnd (x : M) (A : Module.End ℝ (TangentSpace J (f x))) :
    Module.End ℝ (TangentSpace I x) :=
  let D := LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap (full x)
  D.symm.conj A

theorem trace_restrictEnd (x : M) (A : Module.End ℝ (TangentSpace J (f x))) :
    LinearMap.trace ℝ _ (restrictEnd I J f full x A) = LinearMap.trace ℝ _ A :=
  LinearMap.trace_conj' _ _

variable [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 2 F (fun y : N => TangentSpace J y)]

def hessianTrace (V : N → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ _ (restrictEnd I J f full x (raisedHessian J V (f x)).toLinearMap)

theorem hessianTrace_eq (V : N → ℝ) (x : M) :
    hessianTrace I J f full V x = Kahler.hessianTrace J V (f x) :=
  trace_restrictEnd I J f full x _

variable [FiniteDimensional ℝ E] [J.Boundaryless]

def RicciLower (A : ℝ) : Prop :=
  letI := inducedTangentMetric I J f (fun x => (full x).injective)
  ∀ x : M, ∀ v : TangentSpace I x,
    let w := mfderiv I J f x v;
    -A * ⟪v,v⟫ ≤ LinearMap.trace ℝ _ (restrictEnd I J f full x (riemannEnd J (f x) w w))

theorem ricciLower {A : ℝ} (low : ManifoldRicciLower (M := N) J A) :
    RicciLower I J f full A := by
  let := inducedTangentMetric I J f (fun x => (full x).injective)
  intro x v
  dsimp only
  rw [inducedTangentMetric_inner, trace_restrictEnd]
  exact low (f x) (mfderiv I J f x v)

end Kahler.Domain
