module

public import Kahler.TraceOrder
public import Kahler.LogInverseTrace
import Kahler.CoverComparison

/-! # Domination by the inverse trace and comparison of implicit steps

The coefficient in the metric comparison may be chosen at a single
point. This matters for Claim 2.4, where the coefficient is the
reciprocal of the trace at that point, with no uniform bound assumed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Matrix MatrixCalculus ComplexCoordinates
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- Each inverse eigenvalue is bounded by their sum. -/
private theorem diagonal_domination {d : ι → ℝ} (hp : ∀ j, 0 < d j) {s : ℝ}
    (hs : 0 ≤ s) (bound : s * Wedge.trace (fun j => (d j)⁻¹) ≤ 1) :
    (weights d - (s : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  rw [weights, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  refine PosSemidef.diagonal fun j => ?_
  have le : (d j)⁻¹ ≤ Wedge.trace (fun i => (d i)⁻¹) :=
    Finset.single_le_sum (f := fun i => (d i)⁻¹)
      (fun i _ => (inv_pos.mpr (hp i)).le) (Finset.mem_univ j)
  have h := (mul_le_mul_of_nonneg_left le hs).trans bound
  rw [← div_eq_mul_inv, div_le_iff₀ (hp j), one_mul] at h
  rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, sub_nonneg]
  exact Complex.real_le_real.mpr h

theorem trace_domination_at (b v : a.Potential) {s : ℝ} (hs : 0 ≤ s)
    {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (bound : s * Wedge.trace (b.frame v (a.e i y)).w ≤ 1) :
    (v.metric i y - (s : ℂ) • b.metric i y).PosSemidef := by
  obtain ⟨hv, hb⟩ := b.fromNormal_center_metrics v hy
  have hu := (b.fromNormal_metrics v ((a.e i).map_source hy)).self_of_nhds.1
  apply ((isUnit_iff_isUnit_det _).mpr hu).posSemidef_star_right_conjugate_iff.mp
  rw [star_eq_conjTranspose, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hv, hb]
  exact diagonal_domination (b.frame v _).pos hs bound

theorem trace_domination (b v : a.Potential) {s : ℝ} (hs : 0 ≤ s)
    (bound : ∀ x, s * Wedge.trace (b.frame v x).w ≤ 1) :
    ∀ i y, y ∈ (a.e i).source → (v.metric i y - (s : ℂ) • b.metric i y).PosSemidef :=
  fun _ _ hy => b.trace_domination_at v hs hy (bound _)

theorem frame_trace_pos (b g : a.Potential) (hn : 0 < Fintype.card ι) (x : X) :
    0 < Wedge.trace (b.frame g x).w :=
  (b.frame g x).inverse_trace_pos hn

/-- Trace the pointwise inequality b ≤ (tr_g b) g against k. -/
theorem trace_ratio_le (b g k : a.Potential) (hn : 0 < Fintype.card ι) (x : X) :
    Wedge.trace (b.frame k x).w / Wedge.trace (b.frame g x).w ≤
      Wedge.trace (g.frame k x).w := by
  have pos := b.frame_trace_pos g hn x
  have form := b.trace_domination_at g (inv_pos.mpr pos).le (a.point_mem x)
    (by rw [a.point_eq, inv_mul_cancel₀ pos.ne'])
  rw [div_eq_inv_mul]
  exact b.trace_mono_at k g x form

theorem trace_le_mul (b g k : a.Potential) (hn : 0 < Fintype.card ι) (x : X) :
    Wedge.trace (b.frame k x).w ≤
      Wedge.trace (b.frame g x).w * Wedge.trace (g.frame k x).w :=
  (div_le_iff₀' (b.frame_trace_pos g hn x)).mp (b.trace_ratio_le g k hn x)

namespace Represents
variable {b u g k : a.Potential} {t v : ℝ}

/-- The two implicit steps have the same target u. Their contributions
from u cancel after tracing both against k. -/
theorem cross_eq (htg : g.Represents u (fun x => -t * b.ratio g x))
    (hvk : k.Represents u (fun x => -v * b.ratio k x)) (ht : t ≠ 0) (x : X) :
    t * (k.laplacian (b.ratio g) x - v / t * k.laplacian (b.ratio k) x) =
      Wedge.trace (g.frame k x).w - Fintype.card ι := by
  rw [mul_sub, ← mul_assoc t, mul_div_cancel₀ _ ht, htg.implicit_laplacian_along,
    hvk.implicit_laplacian_along, sub_sub_sub_cancel_right, ← k.frame_T_re k, k.frame_T_self]

/-- Cross-scale inequality before averaging over the larger scales. -/
theorem cross (htg : g.Represents u (fun x => -t * b.ratio g x))
    (hvk : k.Represents u (fun x => -v * b.ratio k x))
    (hn : 0 < Fintype.card ι) (ht : 0 < t) (hv : 0 < v) (x : X) :
    (v * Wedge.trace (b.frame k x).w) / (t * Wedge.trace (b.frame g x).w) -
      Fintype.card ι * (v / t) ≤
      v * (k.laplacian (b.ratio g) x - v / t * k.laplacian (b.ratio k) x) := by
  have cmp := mul_le_mul_of_nonneg_left
    (sub_le_sub (b.trace_ratio_le g k hn x) (le_refl (Fintype.card ι : ℝ)))
    (div_pos hv ht).le
  rw [← htg.cross_eq hvk ht.ne' x, ← mul_assoc, div_mul_cancel₀ _ ht.ne', mul_sub,
    div_mul_div_comm, mul_comm (v / t)] at cmp
  exact cmp

end Represents
end Kahler.ComplexCover.Potential
