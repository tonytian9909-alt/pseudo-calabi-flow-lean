module

public import Kahler.CoverSegment
public import Kahler.CoverRatio
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Log density along an affine segment

Normalize one positive Hermitian form and diagonalize the other by
the same congruence. Its determinant factor drops out of log density
differences, leaving scalar log concavity in each diagonal entry.
-/
@[expose] public section
namespace Kahler
open Matrix Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MatrixCalculus

private theorem log_det_diff {G H U : Matrix ι ι ℂ} {w : ι → ℝ}
    (unit : U * G * Uᴴ = 1) (diag : U * H * Uᴴ = weights w) (pos : ∀ i, 0 < w i) :
    Real.log H.det.re - Real.log G.det.re = ∑ i, Real.log (w i) := by
  have g : ‖U.det‖^2 * G.det.re = 1 := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, unit, det_one, Complex.one_re]
  have h : ‖U.det‖^2 * H.det.re = ∏ i, w i := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, diag, weights, det_diagonal,
      ← Complex.ofReal_prod, Complex.ofReal_re]
  have hg := right_ne_zero_of_mul (g.trans_ne one_ne_zero)
  have hh := right_ne_zero_of_mul (h.trans_ne (Finset.prod_pos (fun i _ => pos i)).ne')
  have ratio : H.det.re / G.det.re = ∏ i, w i := by
    rw [div_eq_iff hg, ← h, mul_right_comm, g, one_mul]
  rw [← Real.log_div hh hg, ratio, Real.log_prod (fun i _ => (pos i).ne')]

/-- Log determinant is concave on positive Hermitian matrices.
The two matrices need not commute. -/
theorem concaveOn_log_det :
    ConcaveOn ℝ {G : Matrix ι ι ℂ | G.PosDef} (fun G => Real.log G.det.re) := by
  constructor
  · intro G hG H hH r s hr hs hrs
    change G.PosDef at hG
    change H.PosDef at hH
    change (r • G + s • H).PosDef
    rcases hr.eq_or_lt with he | hp
    · rw [← he, zero_add] at hrs
      simpa only [← he, zero_smul, zero_add, hrs, one_smul] using hH
    exact (hG.smul hp).add_posSemidef (hH.posSemidef.smul hs)
  intro G hG H hH r s hr hs hrs
  obtain ⟨U, w, _, hw, unit, diag⟩ := simultaneous_frame hG hH
  have pos (i : ι) : 0 < r + s * w i := by
    simpa only [mem_Ioi, smul_eq_mul, mul_one] using
      strictConcaveOn_log_Ioi.concaveOn.1 zero_lt_one (hw i) hr hs hrs
  have chord : U * (r • G + s • H) * Uᴴ = weights (fun i => r + s * w i) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, unit, diag, weights, weights,
      ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
    congr 1
    funext i
    simp only [Pi.smul_apply, Complex.real_smul,
      mul_one, Complex.ofReal_add, Complex.ofReal_mul]
  have bound : s * (∑ i, Real.log (w i)) ≤ ∑ i, Real.log (r + s * w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] using
      strictConcaveOn_log_Ioi.concaveOn.2 zero_lt_one (hw i) hr hs hrs
  rw [← log_det_diff unit diag hw, ← log_det_diff unit chord pos] at bound
  simp only [smul_eq_mul]
  linarith only [bound, congrArg (fun t => t * Real.log G.det.re) hrs]

end MatrixCalculus

namespace ComplexCover.Potential
variable {κ X : Type*} [TopologicalSpace X] {a : ComplexCover ι κ X}
  (b k u : a.Potential) {t B : ℝ}

/-- Concavity with respect to an arbitrary, fixed reference metric. -/
theorem ratio_segment_concave (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    (1-t) * b.ratio k x + t * b.ratio u x ≤ b.ratio (k.segment u t) x := by
  have hy := a.point_mem x
  have eq (v : a.Potential) : b.ratio v x =
      Real.log (v.metric (a.index x) (a.point x)).det.re -
      Real.log (b.metric (a.index x) (a.point x)).det.re := by
    simpa only [point_eq] using b.ratio_log v hy
  have pos (v : a.Potential) : (v.metric (a.index x) (a.point x)).PosDef := v.positive _ _ hy
  have cmp := MatrixCalculus.concaveOn_log_det.2 (pos k) (pos u)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at cmp
  have seg : (k.segment u t).metric (a.index x) (a.point x) =
      (1-t) • k.metric (a.index x) (a.point x) + t • u.metric (a.index x) (a.point x) := by
    rw [k.segment_metric u ht hy, smul_sub, sub_smul, one_smul]
    abel
  rw [eq, eq, eq, seg]
  linarith only [cmp]

/-- A common lower bound on the endpoint densities holds on the whole
segment with exactly the same constant. -/
theorem ratio_segment_lower (ht : t ∈ Icc (0 : ℝ) 1) (x : X)
    (hk : -B ≤ b.ratio k x) (hu : -B ≤ b.ratio u x) :
    -B ≤ b.ratio (k.segment u t) x := by
  refine le_trans ?_ (b.ratio_segment_concave k u ht x)
  exact (show -B = (1-t) * -B + t * -B by rw [← add_mul, sub_add_cancel, one_mul]).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hu ht.1))

end ComplexCover.Potential
end Kahler
