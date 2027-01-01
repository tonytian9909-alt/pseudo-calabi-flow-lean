module

public import Kahler.Energy.CoverAubinComparison
import Kahler.CoverComparison

/-! # A metric upper bound from a lower bound and a volume ratio

For a moving eigenvalue, the product of the remaining eigenvalues is
at least θ^(n−1). A common normal frame transfers the resulting upper
bound to every chart, including in complex dimension one.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Matrix MatrixCalculus
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b v : a.Potential) {D θ : ℝ}

theorem metric_upper_of_eigenvalues {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (bound : ∀ j, (b.frame v (a.e i y)).a j ≤ D) :
    ((D : ℂ) • b.metric i y - v.metric i y).PosSemidef := by
  obtain ⟨hv, hb⟩ := b.fromNormal_center_metrics v hy
  have hu := (b.fromNormal_metrics v ((a.e i).map_source hy)).self_of_nhds.1
  apply ((isUnit_iff_isUnit_det _).mpr hu).posSemidef_star_right_conjugate_iff.mp
  rw [star_eq_conjTranspose, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hv, hb,
    weights, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  refine PosSemidef.diagonal fun j => ?_
  rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
  exact Complex.real_le_real.mpr (bound j)

/-- Only the volume ratio at the point of comparison is needed. -/
theorem metric_upper_of_lower (ht : 0 < θ)
    (lower : ∀ i y, y ∈ (a.e i).source →
      (v.metric i y - (θ : ℂ) • b.metric i y).PosSemidef)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (volume : Real.exp (b.ratio v (a.e i y)) ≤ D) :
    ((((D / θ ^ (Fintype.card ι - 1)) : ℝ) : ℂ) • b.metric i y - v.metric i y).PosSemidef := by
  apply b.metric_upper_of_eigenvalues v hy
  intro j
  have cof := cofactor_ge (b := b) (u := v) ht.le
    (by simpa only [Complex.coe_smul] using lower) (a.e i y) j
  rw [NormalPair.w, ← div_eq_mul_inv, le_div_iff₀ ((b.frame v _).pos j)] at cof
  exact (le_div_iff₀' (pow_pos ht _)).mpr (cof.trans volume)

end Kahler.ComplexCover.Potential
