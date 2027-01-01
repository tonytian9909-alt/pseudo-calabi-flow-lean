module

public import Kahler.ManifoldCover
public import Kahler.LinearizedPotential
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.NormNum

/-! # A positive Hermitian field on the complex tangent spaces

The first slot is linear and the second is conjugate linear. The entries
are evaluated on the images of coordinate vectors by the actual complex
differential of the inverse chart. Continuity is imposed on these scalar
functions before a finite subcover is selected. Neither closedness nor a
local primitive is needed for the transition law.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Matrix Set Manifold ComplexCoordinates
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
local notation "W" => (ι → ℂ)
local notation "J" => 𝓘(ℂ, W)

namespace ComplexCover

/-- Push a model vector into the tangent space by an inverse chart. -/
def chartPush (x : M) (y : W) : W →L[ℂ] TangentSpace J ((chartAt W x).symm y) :=
  (mfderiv J J (chartAt W x).symm y).comp (tangentSpaceCastModel J y).symm.toContinuousLinearMap

theorem chartPush_injective [IsManifold J ∞ M] {x : M} {y : W} (hy : y ∈ (chartAt W x).target) :
    Function.Injective (chartPush x y) := by
  have mem : y ∈ (extChartAt J x).target := by
    rw [extChartAt_target]
    exact ⟨hy, y,rfl⟩
  have inv := isInvertible_mfderivWithin_extChartAt_symm mem
  rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at inv
  exact inv.injective.comp (tangentSpaceCastModel J y).symm.injective

end ComplexCover

open ComplexCover (chartPush)

structure HermitianField (ι M : Type*) [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (ι → ℂ) M] [DecidableEq ι] where
  form : ∀ x : M, TangentSpace 𝓘(ℂ, ι → ℂ) x →ₗ[ℂ]
    TangentSpace 𝓘(ℂ, ι → ℂ) x →ₛₗ[starRingEnd ℂ] ℂ
  hermitian : ∀ x v w, star (form x v w) = form x w v
  positive : ∀ x v, v ≠ 0 → 0 < form x v v
  cont : ∀ (x : M) (i j : ι), ContinuousOn (fun y =>
    form ((chartAt (ι → ℂ) x).symm y) (chartPush x y (X i)) (chartPush x y (X j)))
    (chartAt (ι → ℂ) x).target

namespace HermitianField
variable [DecidableEq ι] (h : HermitianField ι M)

/-- The pullback on arbitrary model vectors, also outside the chosen
finite list of charts. -/
def pair (x : M) (y v w : W) : ℂ :=
  h.form ((chartAt W x).symm y) (chartPush x y v) (chartPush x y w)

def matrix (x : M) (y : W) : Matrix ι ι ℂ :=
  LinearMap.toMatrix₂Aux ℂ (chartPush x y ∘ X) (chartPush x y ∘ X)
    (h.form ((chartAt W x).symm y))

theorem matrix_apply (x : M) (y : W) (i j : ι) :
    h.matrix x y i j = h.pair x y (X i) (X j) := rfl

theorem matrix_continuous (x : M) : ContinuousOn (h.matrix x) (chartAt W x).target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_matrix fun i j => (continuousOn_iff_continuous_domRestrict.mp (h.cont x i j))

/-- In the row convention the conjugation belongs to the second vector. -/
theorem pair_eq (x : M) (y v w : W) :
    h.pair x y v w = v ⬝ᵥ (h.matrix x y *ᵥ star w) := by
  conv_lhs => rw [expand v,expand w]
  rw [dotProduct_mulVec]
  simp only [pair, matrix, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    map_smulₛₗ, starRingEnd_apply, smul_eq_mul, dotProduct, vecMul, Pi.star_apply,
    LinearMap.toMatrix₂Aux_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem matrix_hermitian (x : M) (y : W) : (h.matrix x y).IsHermitian :=
  IsHermitian.ext fun _ _ => h.hermitian _ _ _

variable [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]

theorem matrix_posDef {x : M} {y : W} (hy : y ∈ (chartAt W x).target) :
    (h.matrix x y).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (h.matrix_hermitian x y)
  intro v hv
  have p := h.positive _ (chartPush x y (star v))
    ((map_ne_zero_iff _ (ComplexCover.chartPush_injective hy)).mpr (star_ne_zero.mpr hv))
  change 0 < h.pair x y (star v) (star v) at p
  rwa [h.pair_eq,star_star] at p

omit [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] in
private theorem form_cast {x x' : M} (hx : x = x') (v w : TangentSpace J x) :
    h.form x v w = h.form x' (tangentSpaceCast J x x' v) (tangentSpaceCast J x x' w) := by
  subst x'
  rfl

variable [CompactSpace M]

local notation "A" => ComplexCover.of_manifold ι M
variable {i j : ComplexCover.centers ι M} {y : ι → ℂ}

def coeff (i : ComplexCover.centers ι M) (y : W) : Matrix ι ι ℂ := h.matrix i.val y

theorem coeff_posDef (hi : y ∈ ((A).e i).source) : (h.coeff i y).PosDef :=
  h.matrix_posDef hi

omit [DecidableEq ι] in
/-- Inverse chart differentials at the same point, with the necessary
change of the base index of the tangent space made explicit. -/
theorem chartPush_transition (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target)
    (v : W) :
    tangentSpaceCast J ((A).e i y) ((A).e j ((A).tr i j y)) (chartPush i.val y v) =
      chartPush j.val ((A).tr i j y) (fderiv ℂ ((A).tr i j) y v) := by
  have ht := ((A).transition i j y hi hj).differentiableAt (by norm_num)
  have hd : MDifferentiableAt J J ((A).e j) ((A).tr i j y) :=
    ((contMDiffOn_chart_symm (I := J) (n := ∞) (x := j.val)).contMDiffAt
      (((A).e j).open_source.mem_nhds ((A).tr_mem hj))).mdifferentiableAt (by simp)
  have chain := ((A).tr_local hi hj).mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp y hd ht.mdifferentiableAt, mfderiv_eq_fderiv] at chain
  exact (DFunLike.congr_fun chain ((tangentSpaceCastModel J y).symm v)).symm

theorem pair_transition (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target)
    (v w : W) :
    h.pair i.val y v w = h.pair j.val ((A).tr i j y)
      (fderiv ℂ ((A).tr i j) y v) (fderiv ℂ ((A).tr i j) y w) := by
  have e : (A).e i y = (A).e j ((A).tr i j y) := (((A).e j).right_inv hj).symm
  refine (h.form_cast e (chartPush i.val y v) (chartPush i.val y w)).trans ?_
  rw [chartPush_transition hi hj, chartPush_transition hi hj]
  rfl

theorem coeff_transition (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target) :
    h.coeff i y = jac ((A).tr i j) y * h.coeff j ((A).tr i j y) * (jac ((A).tr i j) y)ᴴ := by
  have d : DifferentiableAt ℂ ((A).tr i j) y := ((A).transition i j y hi hj).differentiableAt (by norm_num)
  ext p q : 1
  rw [coeff, h.matrix_apply, h.pair_transition hi hj, h.pair_eq, dotProduct_mulVec]
  simp only [vecMul, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    jac_apply d, coeff]

def toForm : (A).Form where
  coeff := h.coeff
  cont i := h.matrix_continuous i.val
  herm i y _ := h.matrix_hermitian i.val y
  change := h.coeff_transition

end HermitianField
end Kahler
