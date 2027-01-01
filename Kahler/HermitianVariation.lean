module

public import Kahler.TangentField
public import Kahler.ClosedOfPrimitive
public import Kahler.PerturbedForm
import Kahler.CompatibleRegularity

/-! # Positive potential variations as Hermitian tensor fields -/
@[expose] public section
namespace Kahler.HermitianField
open ComplexCover
open scoped Manifold ContDiff ComplexOrder

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℂ) M] [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M]
  {g : HermitianField ι M}
local notation "A" => of_manifold ι M
local notation "D" => fullAtlas ι M

/-- Check positivity on the finite cover. The resulting field realizes
the prescribed variation in the preferred chart of every point. -/
theorem IsKahler.perturb (h : g.IsKahler) {φ : M → ℝ} (sm : (A).SmoothScalar φ)
    (pos : ∀ i y, y ∈ ((A).e i).source → (g.coeff i y + (A).hessian φ i y).PosDef) :
    ∃ k : HermitianField ι M, k.IsKahler ∧ ∀ x y, y ∈ ((D).e x).source →
      k.matrix x y = g.matrix x y + (D).hessian φ x y := by
  have su : (D).SmoothScalar φ := (fullAtlas_compatible ι M).smoothScalar_iff.mp sm
  let H := g.fullForm.addHessian su
  have hk : H.IsKahler := (H.isKahler_iff_of_cover (fun i : centers ι M => i.val)
    (of_manifold ι M).covers).mpr ⟨h.fullForm.locallyKahler.primitive.addHessian su, pos⟩
  exact ⟨H.tangentField hk.positive, H.tangentField_isKahler hk,
    fun x _ hy => H.matrix_tangentField hk.positive (i := x) hy⟩

end Kahler.HermitianField
