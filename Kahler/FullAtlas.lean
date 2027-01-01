module

public import Kahler.ClosedManifold
public import Kahler.CoverCompatibility
import Kahler.HermitianPull
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.NormNum

/-! # Hermitian fields on the full family of preferred charts

Every point supplies a chart, so the coordinate formulas for a tensor
can be read back in the preferred chart at any point. Compactness enters
only when comparing this family with the extracted finite cover.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Bundle Matrix Manifold ComplexCoordinates
open scoped Manifold ContDiff

namespace ComplexCover
variable (ι M : Type*) [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]

/-- The inverse of the chart at each point, with no subcover selection. -/
def fullAtlas : ComplexCover ι M M where
  e x := (chartAt (ι → ℂ) x).symm
  covers x := ⟨x, mem_chart_source _ x⟩
  transition i j _ hi hj := by
    have h := atlas_transition (𝕜 := ℂ) (n := ∞)
      (chart_mem_atlas (ι → ℂ) i) (chart_mem_atlas (ι → ℂ) j)
    exact (h.of_le (by simp : (4 : ℕ∞ω) ≤ ∞)).contDiffAt
      ((OpenPartialHomeomorph.open_source _).mem_nhds ⟨hi, hj⟩)

variable {M} in
theorem fullAtlas_mem (x : M) :
    x ∈ ((fullAtlas ι M).e x).target :=
  mem_chart_source _ x

theorem fullAtlas_compatible [CompactSpace M] :
    (fullAtlas ι M).Compatible (of_manifold ι M) where
  forward {i j y} hi hj := ((fullAtlas ι M).transition i j.val y hi hj).differentiableAt (by simp)
  backward {j i y} hj hi := ((fullAtlas ι M).transition j.val i y hj hi).differentiableAt (by simp)

end ComplexCover

namespace HermitianField
open ComplexCover (chartPush fullAtlas)

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]
local notation "W" => (ι → ℂ)
local notation "J" => 𝓘(ℂ, W)
local notation "A" => fullAtlas ι M
variable {i j : M} {y : ι → ℂ}

/-- Change coordinates before pushing a vector into the tangent space.
Both charts can be chosen freely among the preferred charts. -/
theorem full_chartPush_transition
    (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target) (v : W) :
    tangentSpaceCast J ((A).e i y) ((A).e j ((A).tr i j y)) (chartPush i y v) =
      chartPush j ((A).tr i j y) (fderiv ℂ ((A).tr i j) y v) := by
  have ht := ((A).transition i j y hi hj).differentiableAt (by norm_num)
  have hd : MDifferentiableAt J J ((A).e j) ((A).tr i j y) :=
    ((contMDiffOn_chart_symm (I := J) (n := ∞) (x := j)).contMDiffAt
      (((A).e j).open_source.mem_nhds ((A).tr_mem hj))).mdifferentiableAt (by simp)
  have chain := ((A).tr_local hi hj).mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp y hd ht.mdifferentiableAt, mfderiv_eq_fderiv] at chain
  exact (DFunLike.congr_fun chain ((tangentSpaceCastModel J y).symm v)).symm

variable [DecidableEq ι] (h : HermitianField ι M)

omit [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] in
theorem cast_form {x x' : M} (hx : x = x') (v w : TangentSpace J x) :
    h.form x v w = h.form x' (tangentSpaceCast J x x' v) (tangentSpaceCast J x x' w) := by
  subst x'
  rfl

theorem full_pair_transition (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target)
    (v w : W) :
    h.pair i y v w = h.pair j ((A).tr i j y)
      (fderiv ℂ ((A).tr i j) y v) (fderiv ℂ ((A).tr i j) y w) := by
  have e : (A).e i y = (A).e j ((A).tr i j y) := (((A).e j).right_inv hj).symm
  refine (h.cast_form e (chartPush i y v) (chartPush i y w)).trans ?_
  rw [full_chartPush_transition hi hj, full_chartPush_transition hi hj]
  rfl

theorem full_matrix_transition
    (hi : y ∈ ((A).e i).source) (hj : (A).e i y ∈ ((A).e j).target) :
    h.matrix i y = jac ((A).tr i j) y * h.matrix j ((A).tr i j y) * (jac ((A).tr i j) y)ᴴ := by
  apply congruence_of_pair (F := (A).tr i j)
    (((A).transition i j y hi hj).differentiableAt (by norm_num))
  intro v w
  rw [← h.pair_eq, ← h.pair_eq, h.full_pair_transition hi hj]

/-- Coordinate matrices on every preferred chart of the given manifold. -/
def fullForm : (A).Form where
  coeff := h.matrix
  cont := h.matrix_continuous
  herm i y _ := h.matrix_hermitian i y
  change := h.full_matrix_transition

theorem IsKahler.fullForm {g : HermitianField ι M} (k : g.IsKahler) :
    g.fullForm.IsKahler where
  positive _ _ hy := g.matrix_posDef hy
  smooth := k.smooth
  closed := k.closed

end HermitianField
end Kahler
