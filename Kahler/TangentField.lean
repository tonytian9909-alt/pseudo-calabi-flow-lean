module

public import Kahler.FullAtlas
public import Kahler.TangentPull
import Mathlib.Tactic.NormNum

/-! # Recovering a Hermitian field from its compatible coefficient matrices

Use the preferred chart at the point to define the field. Recover the
matrix in every chart by differentiating the transition map. Only
equalities on chart sources contribute to this inverse construction.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Manifold Matrix ComplexCoordinates ComplexCover
open scoped Manifold ContDiff Matrix.Norms.Operator ComplexOrder Topology

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]
local notation "W" => (ι → ℂ)
local notation "J" => 𝓘(ℂ, W)
local notation "A" => fullAtlas ι M

theorem ComplexCover.chartPull_transition {i : M} {y : W}
    (hy : y ∈ ((A).e i).source) (v : W) :
    let x := (A).e i y
    chartPull x (chartPush i y v) = fderiv ℂ ((A).tr i x) y v := by
  intro x
  have hx := fullAtlas_mem ι x
  have mv : (A).e i y ∈ ((A).e x).target := hx
  let z := (A).tr i x y
  have eq : (A).e x z = x := ((A).e x).right_inv hx
  have trans := HermitianField.full_chartPush_transition hy mv v
  have key := chartPull_push (ι := ι) (j := x) (y := z) ((A).tr_mem mv) eq
    (fderiv ℂ ((A).tr i x) y v) rfl
  rw [← trans] at key
  exact key

variable [DecidableEq ι]
namespace ComplexCover.Form
variable (H : (fullAtlas ι M).Form)

/-- This construction uses the centered chart, without choosing a subcover. -/
def tangentPair (x : M) := pullHermitian (ι := ι) x (H.coeff x (chartAt W x x))

theorem tangentPair_chart {i : M} {y : W} (hy : y ∈ ((A).e i).source) (j k : ι) :
    H.tangentPair ((A).e i y) (chartPush i y (X j)) (chartPush i y (X k)) = H.coeff i y j k := by
  let x := (A).e i y
  have hx : (A).e i y ∈ ((A).e x).target := fullAtlas_mem ι x
  have d : DifferentiableAt ℂ ((A).tr i x) y := ((A).transition i x y hy hx).differentiableAt (by norm_num)
  erw [tangentPair,pullHermitian_apply,chartPull_transition hy,chartPull_transition hy,
    H.change hy hx,dotProduct_mulVec]
  change (fderiv ℂ ((A).tr i x) y (X j) ᵥ* H.coeff x ((A).tr i x y)) ⬝ᵥ
    star (fderiv ℂ ((A).tr i x) y (X k)) = _
  simp only [vecMul,dotProduct,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,jac_apply d]

def tangentField (pos : ∀ i y, y ∈ ((A).e i).source → (H.coeff i y).PosDef) :
    HermitianField ι M where
  form := H.tangentPair
  hermitian x := pullHermitian_hermitian x (H.herm x _ ((chartAt W x).map_source (mem_chart_source _ x)))
  positive x := pullHermitian_positive x (pos x _ ((chartAt W x).map_source (mem_chart_source _ x)))
  cont i j k := by
    have h : ContinuousOn (fun y => H.coeff i y j k) ((A).e i).source :=
      (continuous_id.matrix_elem j k).comp_continuousOn (H.cont i)
    exact h.congr fun y hy => H.tangentPair_chart (i := i) hy j k

theorem matrix_tangentField (pos : ∀ i y, y ∈ ((A).e i).source → (H.coeff i y).PosDef) {i : M} {y : W} (hy : y ∈ ((A).e i).source) :
    (H.tangentField pos).matrix i y = H.coeff i y :=
  Matrix.ext fun j k => H.tangentPair_chart hy j k

theorem tangentField_isKahler (k : H.IsKahler) : (H.tangentField k.positive).IsKahler where
  smooth i := (k.smooth i).congr fun _ hy => H.matrix_tangentField _ (i := i) hy
  closed i y hy := by
    have eq : (H.tangentField k.positive).chartForm i =ᶠ[𝓝 y] fundamental ∘ H.coeff i := by
      filter_upwards [((A).e i).open_source.mem_nhds hy] with z hz
      exact congrArg fundamental (H.matrix_tangentField k.positive (i := i) hz)
    exact eq.extDeriv_eq.trans (k.closed i y hy)

end ComplexCover.Form

namespace HermitianField

/-- Evaluation in a chart containing x determines the tensor at x. -/
theorem form_eq_of_matrix {g h : HermitianField ι M} {i : M} {y : W}
    (hy : y ∈ (chartAt W i).target) (eq : g.matrix i y = h.matrix i y) :
    g.form ((chartAt W i).symm y) = h.form ((chartAt W i).symm y) := by
  have onto : Function.Surjective (chartPush i y) := by
    have mem : y ∈ (extChartAt J i).target := by
      rw [extChartAt_target]
      exact ⟨hy, y,rfl⟩
    have inv := isInvertible_mfderivWithin_extChartAt_symm mem
    rw [modelWithCornersSelf_coe,Set.range_id,mfderivWithin_univ] at inv
    exact inv.surjective.comp (tangentSpaceCastModel J y).symm.surjective
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := onto v
  obtain ⟨w,rfl⟩ := onto w
  change g.pair i y v w = h.pair i y v w
  rw [g.pair_eq,h.pair_eq,eq]

/-- Equality is tested on the selected finite cover, never on extensions
outside the domains of the charts. -/
theorem ext_of_coeff [CompactSpace M] {g h : HermitianField ι M}
    (eq : ∀ i y, y ∈ ((of_manifold ι M).e i).source → g.coeff i y = h.coeff i y) :
    g = h := by
  have same : g.form = h.form := by
    funext x
    obtain ⟨i,hi⟩ := (of_manifold ι M).covers x
    have p := form_eq_of_matrix (g := g) (h := h) (i := i.val)
      ((of_manifold ι M).e i |>.map_target hi) (eq i _ (((of_manifold ι M).e i).map_target hi))
    have hx := ((of_manifold ι M).e i).right_inv hi
    change g.form (((of_manifold ι M).e i) _) = h.form (((of_manifold ι M).e i) _) at p
    rwa [hx] at p
  cases g
  cases h
  congr

end HermitianField

end Kahler
