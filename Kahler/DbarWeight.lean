module

public import Kahler.LogHolomorphic
public import Kahler.ScaledWeight
public import Kahler.CoverSegment
import Kahler.CoverShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonsingular weights for the holomorphic correction

Tian–Zheng (3.16)–(3.21). Only ε > 0 is used to solve ∂̄. The ε = 0
formula below is meaningful off the zero set and will be used only
almost everywhere, never to take a Hessian at a zero.
-/
@[expose] public section
namespace Kahler
open Filter Topology

variable {E : Type*} {P : E → ℝ} {h : E → ℂ} {x q : E} {t b ε η : ℝ}

noncomputable def dbarWeight (P : E → ℝ) (q : E) (h : E → ℂ) (t b ε : ℝ) (x : E) : ℝ :=
  t * P x + (1-b/2) * Real.log (‖h x‖^2 + ε) - t * P q

theorem dbarWeight_cancel (P : E → ℝ) (q : E) (t b : ℝ) (nz : h x ≠ 0) :
    ‖h x‖ ^ 2 * Real.exp (-dbarWeight P q h t b 0 x) =
      scaledWeight (fun y => t * P y) q 0 b h x := by
  have pos := norm_pos_iff.mpr nz
  rw [scaledWeight_apply,dbarWeight,add_zero,Real.log_pow,Real.rpow_def_of_pos pos,
    ← Real.exp_log (pow_pos pos 2),Real.log_pow,← Real.exp_add,← Real.exp_add]
  congr 1
  push_cast
  ring

theorem dbarWeight_mono (P : E → ℝ) (q : E) (t : ℝ) (hb : b ≤ 2)
    (hp : 0 < ‖h x‖^2 + ε) (le : ε ≤ η) :
    dbarWeight P q h t b ε x ≤ dbarWeight P q h t b η x := by
  have cmp := Real.log_le_log hp (add_le_add_right le (‖h x‖^2))
  unfold dbarWeight
  linarith only [mul_le_mul_of_nonneg_left cmp (show 0 ≤ 1-b/2 by linarith)]

theorem dbarWeight_bound (P : E → ℝ) (q : E) (t : ℝ) (hb : b ≤ 2) (he : 0 ≤ ε)
    (nz : h x ≠ 0) :
    ‖h x‖ ^ 2 * Real.exp (-dbarWeight P q h t b ε x) ≤
      scaledWeight (fun y => t * P y) q 0 b h x := by
  rw [← dbarWeight_cancel P q t b nz]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (dbarWeight_mono P q t hb (by simpa using pow_pos (norm_pos_iff.mpr nz) 2) he)))
    (sq_nonneg _)

theorem dbarWeight_limit (P : E → ℝ) (q : E) (t b : ℝ) (nz : h x ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => Real.exp (-dbarWeight P q h t b (s n) x)) atTop
      (𝓝 (Real.exp (-dbarWeight P q h t b 0 x))) := by
  have hp : ‖h x‖^2 + 0 ≠ 0 := by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
  exact (((tendsto_const_nhds.add
    (((tendsto_const_nhds.add hs).log hp).const_mul (1-b/2))).sub_const (t * P q)).neg).rexp

/-- A lower bound on a neighborhood, uniform as ε tends to zero.
At zeros we compare with ε = 1, without evaluating the singular logarithm. -/
theorem dbarWeight_lower [TopologicalSpace E] (q : E) (t : ℝ) (hb : b ≤ 2)
    (cp : ContinuousAt P x) (ch : ContinuousAt h x) :
    ∃ V ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y ∈ V,
      c ≤ Real.exp (-dbarWeight P q h t b ε y) := by
  let f y := Real.exp (-dbarWeight P q h t b 1 y)
  have cf : ContinuousAt f x :=
    (((continuousAt_const.mul cp).add (continuousAt_const.mul
      (((ch.norm.pow 2).add continuousAt_const).log (show ‖h x‖^2 + 1 ≠ 0 by positivity)))).sub
        continuousAt_const).neg.rexp
  have hp : 0 < f x := Real.exp_pos _
  refine ⟨{y | f x/2 < f y},cf.preimage_mem_nhds (lt_mem_nhds (half_lt_self hp)),
    f x/2,half_pos hp,?_⟩
  intro ε he hi y hy
  exact (show f x/2 < f y from hy).le.trans (Real.exp_le_exp.mpr (neg_le_neg
    (dbarWeight_mono P q t hb (by positivity) hi)))

open ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

/-- Pointwise curvature comparison before taking the limit. -/
theorem dbarWeight_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : (ι → ℂ) → ℝ} {g : (ι → ℂ) → ℂ} {y : ι → ℂ}
    (p : ι → ℂ) (t : ℝ) (hb : b ≤ 2) (he : 0 < ε)
    (dv : ContDiffAt ℝ 2 v y) (dg : ContDiffAt ℂ 2 g y) :
    ContDiffAt ℝ 2 (dbarWeight v p g t b ε) y ∧
      (gram X Y (complexify (dbarWeight v p g t b ε)) y -
        t • gram X Y (complexify v) y).PosSemidef := by
  have dl := smooth_log_regularized dg he
  refine ⟨((contDiffAt_const.mul dv).add (contDiffAt_const.mul dl)).sub contDiffAt_const,?_⟩
  unfold dbarWeight
  rw [gram_complexify_sub_const,gram_real_linear X Y t (1-b/2)
    (contDiff_ofReal dv) (contDiff_ofReal dl), add_sub_cancel_left]
  exact (gram_log_regularized dg he).smul (show 0 ≤ 1-b/2 by linarith)

end Kahler
