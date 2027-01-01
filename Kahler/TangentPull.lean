module

public import Kahler.ManifoldHermitian

/-! # Hermitian forms from coefficients in the centered chart

The coordinate map on the tangent fiber is the actual differential of
the chart. The row convention places the conjugation in the second slot.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Bundle Matrix Set Manifold
open scoped Manifold ContDiff ComplexOrder

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
local notation "W" => (ι → ℂ)
local notation "J" => 𝓘(ℂ, W)

/-- Express a tangent vector in the chart centered at its base point. -/
def chartPull (x : M) : TangentSpace J x →ₗ[ℂ] W :=
  (NormedSpace.fromTangentSpace (𝕜 := ℂ) (extChartAt J x x)).toLinearEquiv.toLinearMap.comp
    (mfderiv J J (extChartAt J x) x).toLinearMap

theorem chartPull_injective [IsManifold J ∞ M] (x : M) :
    Function.Injective (chartPull (ι := ι) x) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℂ) (extChartAt J x x)).injective.comp
    (isInvertible_mfderiv_extChartAt (I := J) (mem_extChartAt_source x)).injective

/-- The explicit base-point equality justifies the cast between tangent
fibers when the point was first written as an inverse chart value. -/
theorem chartPull_push [IsManifold J ∞ M] {x j : M} {y : W}
    (hy : y ∈ (chartAt W j).target) (e : (chartAt W j).symm y = x) (v : W)
    (center : j = x) :
    chartPull x (tangentSpaceCast J ((chartAt W j).symm y) x (chartPush j y v)) = v := by
  subst j
  have eq : chartAt W x x = y := (congrArg (chartAt W x) e.symm).trans
    ((chartAt W x).right_inv hy)
  subst y
  have inv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := J)
    (mem_extChartAt_source x)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at inv
  exact DFunLike.congr_fun inv ((NormedSpace.fromTangentSpace (𝕜 := ℂ)
    (extChartAt J x x)).symm v)

/-- Pull a coefficient matrix back to the complex tangent fiber. -/
def pullHermitian (x : M) (G : Matrix ι ι ℂ) :
    TangentSpace J x →ₗ[ℂ] TangentSpace J x →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun v w => chartPull x v ⬝ᵥ (G *ᵥ star (chartPull x w)))
    (fun _ _ _ => by rw [map_add, add_dotProduct])
    (fun _ _ _ => by rw [map_smul, smul_dotProduct]; rfl)
    (fun _ _ _ => by rw [map_add, star_add, mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [map_smul, star_smul, mulVec_smul, dotProduct_smul]; rfl)

theorem pullHermitian_apply (x : M) (G : Matrix ι ι ℂ) (v w : TangentSpace J x) :
    pullHermitian x G v w = chartPull x v ⬝ᵥ (G *ᵥ star (chartPull x w)) := rfl

theorem pullHermitian_hermitian (x : M) {G : Matrix ι ι ℂ} (h : G.IsHermitian)
    (v w : TangentSpace J x) : star (pullHermitian x G v w) = pullHermitian x G w v := by
  rw [pullHermitian_apply, pullHermitian_apply, dotProduct_mulVec, dotProduct_star,
    star_vecMul, h.eq, star_star]

theorem pullHermitian_positive [IsManifold J ∞ M] (x : M) {G : Matrix ι ι ℂ} (h : G.PosDef)
    (v : TangentSpace J x) (hv : v ≠ 0) : 0 < pullHermitian x G v v := by
  have ne : chartPull (ι := ι) x v ≠ 0 :=
    (map_ne_zero_iff _ (chartPull_injective x)).mpr hv
  simpa only [star_star, pullHermitian_apply] using
    h.dotProduct_mulVec_pos (star_ne_zero.mpr ne)

end Kahler.ComplexCover
