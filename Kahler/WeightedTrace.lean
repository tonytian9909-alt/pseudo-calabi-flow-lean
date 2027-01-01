module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponentially weighted traces in a diagonal frame

The square in the Yau calculation is independent of both the equation for the
weight and the choice of spatial or parabolic operator. A complex derivative
may be viewed as a vector in the real inner product space ℂ. The proof sums
squares *before* contracting, so it needs no derivative of the eigenvectors.
-/

@[expose] public section
noncomputable section
namespace Kahler
open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same completion works with real or complex entries. -/
theorem weighted_square {a : ℝ} (ha : 0 < a) (h y : E) :
    ‖h‖^2 * a + 2 * ⟪h,y⟫ + ‖y‖^2 / a = ‖a • h + y‖^2 / a := by
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  field_simp

/-- aᵢ are the positive diagonal entries of the new metric, hᵢ the first
derivatives of H, and yᵢⱼ the entries ∂ᵢg'ⱼⱼ in a fixed normal frame.
H may have either sign. -/
structure TraceFrame (ι E : Type*) where
  a : ι → ℝ
  pos : ∀ i, 0 < a i
  h : ι → E
  y : ι → ι → E

namespace TraceFrame
variable [Fintype ι] (f : TraceFrame ι E)

def trace : ℝ := ∑ j, f.a j
def dual : ℝ := ∑ i, (f.a i)⁻¹
def gradSq : ℝ := ∑ i, ‖f.h i‖^2 / f.a i
def cross : ℝ := ∑ i, ⟪f.h i, ∑ j, f.y i j⟫ / f.a i
def third : ℝ := ∑ i, (∑ j, ‖f.y i j‖^2 / f.a j) / f.a i

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem trace_nonneg : 0 ≤ f.trace := Finset.sum_nonneg fun i _ => (f.pos i).le
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem dual_nonneg : 0 ≤ f.dual := Finset.sum_nonneg fun i _ => (inv_pos.mpr (f.pos i)).le

omit [InnerProductSpace ℝ E] in
/-- Drop the off-diagonal terms after using the symmetry of the
Kähler derivatives to place the two inverse metric factors on i and j. -/
theorem diagonal_le (T : ι → ι → ι → E) (h : ∀ i j, T i j j = f.y i j) :
    f.third ≤ ∑ i, (∑ j, (∑ k, ‖T i j k‖^2) / f.a j) / f.a i := by
  refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (f.pos j).le) (f.pos i).le
  rw [← h i j]
  exact Finset.single_le_sum (f := fun k => ‖T i j k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- Exact remainder common to Chen–Cheng I (3.7), II (3.44),
III (2.25) and Cheng–Tian (4.114)–(4.117). -/
theorem square_identity :
    f.gradSq * f.trace + 2*f.cross + f.third =
      ∑ i, (∑ j, ‖f.a j • f.h i + f.y i j‖^2 / f.a j) / f.a i := by
  unfold gradSq trace cross third
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← weighted_square (f.pos _) (f.h i), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← inner_sum]
  ring

theorem coercive : 0 ≤ f.gradSq * f.trace + 2*f.cross + f.third := by
  rw [f.square_identity]
  exact Finset.sum_nonneg fun i _ => div_nonneg (Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (f.pos j).le) (f.pos i).le

/-- The spatial lower bound. L is exp(-H) Δ'(exp(H) S), S = tr_g g'.
The curvature estimate supplies Δ'S ≥ source + third. -/
theorem elliptic {L ΔH ΔS b source : ℝ}
    (product : L = (ΔH + f.gradSq)*f.trace + ΔS + 2*f.cross)
    (weight : b ≤ ΔH) (curvature : source + f.third ≤ ΔS) :
    b*f.trace + source ≤ L := by
  linarith only [product, curvature, f.coercive, mul_le_mul_of_nonneg_right weight f.trace_nonneg]

/-- Opposite sign for ∂t − Δ'. The geometric source can now include ∂t S. -/
theorem parabolic {L LH LS b source : ℝ}
    (product : L = (LH - f.gradSq)*f.trace + LS - 2*f.cross)
    (weight : LH ≤ b) (curvature : LS ≤ source - f.third) :
    L ≤ b*f.trace + source := by
  have h := f.elliptic (L := -L) (ΔH := -LH) (ΔS := -LS) (b := -b)
    (source := -source) (by linarith only [product]) (neg_le_neg weight)
    (by linarith only [curvature])
  linarith only [h]

end TraceFrame
end Kahler
