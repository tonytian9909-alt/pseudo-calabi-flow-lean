module

public import Kahler.SimultaneousFrame
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower bounds for the volume in the contact set estimate

The determinant bound is pointwise, so it applies to either sign of the
Ricci form without assuming any global choice of eigenbasis. The scalar
limit compares this lower bound with the contact density in (6.20).
-/
@[expose] public section
namespace Kahler.Contact
open Filter Matrix MatrixCalculus
open scoped Topology ComplexOrder

theorem tendsto_volume_ratio (n : ℕ) (L r : ℝ) :
    Tendsto (fun A : ℝ => (A - L) ^ n / (A + r) ^ n) atTop (𝓝 1) := by
  have top := tendsto_atTop_add_const_right atTop r tendsto_id
  have z : Tendsto (fun A : ℝ => (r + L) / (A + r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub z).pow n
  rw [sub_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with A hA
  change 0 < A + r at hA
  rw [show A - L = (A + r) - (r + L) by ring, ← div_pow, sub_div, div_self hA.ne']

/-- Any fixed fraction below one works in (6.21). -/
theorem eventually_volume_fraction (n : ℕ) (L r : ℝ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ A : ℝ in atTop, 0 < A + r ∧ c * (A + r) ^ n ≤ (A - L) ^ n ∧ L < A := by
  have top := tendsto_atTop_add_const_right atTop r tendsto_id
  filter_upwards [top.eventually (eventually_gt_atTop 0), eventually_gt_atTop L,
    (tendsto_volume_ratio n L r).eventually_const_lt hc] with A ha hl h
  exact ⟨ha, (le_div_iff₀ (pow_pos ha n)).mp h.le, hl⟩

theorem eventually_volume_lower (n : ℕ) (L r : ℝ) :
    ∀ᶠ A : ℝ in atTop, 0 < A + r ∧ 3 / 4 * (A + r) ^ n ≤ (A - L) ^ n ∧ L < A :=
  eventually_volume_fraction n L r (by norm_num)

variable {ι : Type*} {B H R : Matrix ι ι ℂ} {d A L : ℝ}

private theorem posDef_of_lower (hd : 0 < d) (hb : B.PosDef)
    (low : (H - (d : ℂ) • B).PosSemidef) : H.PosDef := by
  have hp : ((d : ℂ) • B).PosDef := by rw [Complex.coe_smul]; exact hb.smul hd
  simpa only [add_comm _ (H - _), sub_add_cancel] using hp.add_posSemidef low

/-- Compare determinants in one simultaneous normal frame. -/
theorem det_lower_of_sub_posSemidef [Fintype ι] [DecidableEq ι] (hd : 0 < d) (hb : B.PosDef)
    (low : (H - (d : ℂ) • B).PosSemidef) :
    d ^ Fintype.card ι * B.det.re ≤ H.det.re := by
  have hh := posDef_of_lower hd hb low
  obtain ⟨U, w, _, _, unit, diag⟩ := simultaneous_frame hb hh
  have bound : d ^ Fintype.card ι ≤ ∏ i, w i := by
    have t := low.mul_mul_conjTranspose_same U
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, unit, diag] at t
    have e (i : ι) : d ≤ w i := by
      have h := (Complex.nonneg_iff.mp (t.diag_nonneg (i := i))).1
      simpa only [Matrix.sub_apply, weights, diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
        sub_nonneg] using h
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hd.le) (fun i _ => e i)
  have b := congrArg Matrix.det unit
  have h := congrArg Matrix.det diag
  rw [det_mul, det_mul, det_one] at b
  rw [det_mul, det_mul, weights, det_diagonal, ← Complex.ofReal_prod] at h
  have rel : H.det = ((∏ i, w i : ℝ) : ℂ) * B.det := by
    calc
      H.det = 1 * H.det := (one_mul _).symm
      _ = _ := by rw [← b, ← h]; ring
  rw [rel, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right bound (Complex.pos_iff.mp hb.det_pos).1.le

private theorem shifted_lower (A : ℝ) (low : ((L : ℂ) • B + R).PosSemidef) :
    ((A : ℂ) • B + R - ((A - L : ℝ) : ℂ) • B).PosSemidef := by
  rw [Complex.ofReal_sub, sub_smul, add_sub_right_comm, sub_sub_cancel]
  exact low

/-- The same threshold that gives the volume estimate makes the form positive. -/
theorem volume_posDef (ha : L < A) (hb : B.PosDef)
    (low : ((L : ℂ) • B + R).PosSemidef) : ((A : ℂ) • B + R).PosDef :=
  posDef_of_lower (sub_pos.mpr ha) hb (shifted_lower A low)

/-- For the signed form R, a single lower bound suffices. -/
theorem det_volume_lower [Fintype ι] [DecidableEq ι] (ha : L < A) (hb : B.PosDef)
    (low : ((L : ℂ) • B + R).PosSemidef) :
    (A - L) ^ Fintype.card ι * B.det.re ≤ ((A : ℂ) • B + R).det.re :=
  det_lower_of_sub_posSemidef (sub_pos.mpr ha) hb (shifted_lower A low)

end Kahler.Contact
