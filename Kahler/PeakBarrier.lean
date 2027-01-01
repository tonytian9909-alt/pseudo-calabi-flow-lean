module

public import Kahler.WeightedDecay
public import Kahler.ChartUpper
public import Kahler.OrbitSmooth
public import Kahler.SmoothPotential
import Kahler.LogHolomorphic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a decaying holomorphic weight to an upper Hessian barrier

The metric used in the weight may differ from the metric for the
Hessian estimate. We only need the chart potentials to differ by
at most rB, including at the pole. The normalizing integral of the
weight cancels. See Tian–Zheng (3.50)–(3.57).
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set ComplexCoordinates
open scoped ContDiff

private theorem neg_log_peak {X : Type*} (h : X → ℂ) (V : X → ℝ) (p : ℝ)
    {ε : ℝ} (he : 0 < ε) (x : X) :
    -Real.log (peakWeight h V p ε x) = V x + -p * Real.log (‖h x‖^2 + ε) := by
  have pos : 0 < ‖h x‖^2 + ε := by positivity
  rw [peakWeight,Real.log_mul (Real.rpow_pos_of_pos pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_rpow pos]
  ring

/-- The loss 2cB accounts for changing the potential at *both* points. -/
theorem barrier_gap {X : Type*} {q x : X} {c B r p C ε d : ℝ} {h : X → ℂ}
    {U V : X → ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C) (he : 0 < ε)
    (bx : |U x - V x| ≤ r*B) (bq : |U q - V q| ≤ r*B)
    (decay : peakWeight h (fun z => c/r * V z) p ε x ≤
      (C+1) * Real.exp (-d) * peakWeight h (fun z => c/r * V z) p ε q) :
    let g (z : X) := c/r * U z + -p * Real.log (‖h z‖^2 + ε)
    d + 1 ≤ g x - (g q - (1 + Real.log (C+1) + 2*c*B)) := by
  let W := peakWeight h (fun z => c/r * V z) p ε
  have pos (z : X) : 0 < W z := by unfold W peakWeight; positivity
  have l := Real.log_le_log (pos x) decay
  rw [Real.log_mul (by positivity) (pos q).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at l
  have bound (y : X) (by' : |U y - V y| ≤ r*B) :
      |c/r * U y + -p * Real.log (‖h y‖^2 + ε) - -Real.log (W y)| ≤ c*B := by
    unfold W
    rw [neg_log_peak _ _ _ he,add_sub_add_right_eq_sub,
      ← mul_sub,abs_mul,abs_of_pos (div_pos hc hr)]
    exact (mul_le_mul_of_nonneg_left by' (div_pos hc hr).le).trans_eq (by field_simp)
  dsimp only
  linarith only [l,(abs_le.mp (bound x bx)).1,(abs_le.mp (bound q bq)).2]

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {i : κ} {k u : a.Potential}
  {S : Set X} {q : X} {B r c C p : ℝ} {d : X → ℝ}

/-- Unnormalized weight in a single chart, with metric potential k. -/
def weight (k : a.Potential) (i : κ) (h : (ι → ℂ) → ℂ) (s p : ℝ) :=
  peakWeight (h ∘ (a.e i).symm) (fun x => s * k.v i ((a.e i).symm x)) p 0

def barrierCost (B c C : ℝ) := max c (1 + Real.log (C+1) + 2*c*B)

omit [DecidableEq ι] in
/-- The holomorphic peak only needs to be supplied to order two.
Smoothness near the pole and every other chart point follows locally. -/
private theorem peak_smooth {h : (ι → ℂ) → ℂ} {z : ι → ℂ} {ε : ℝ}
    (reg : ContDiffAt ℂ 2 h z) (he : 0 < ε) :
    ContDiffAt ℝ ∞ (fun y => Real.log (‖h y‖^2 + ε)) z := by
  obtain ⟨U,hU,op,mem⟩ := mem_nhds_iff.mp (reg.eventually (by simp))
  have sm := holomorphic_smooth (f := h) op (fun y hy =>
    ((show ContDiffAt ℂ 2 h y from hU hy).of_le (by norm_num)).contDiffWithinAt)
  exact ((((sm.contDiffAt (op.mem_nhds mem)).restrict_scalars ℝ).norm_sq ℂ).add
    contDiffAt_const).log (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'

/-- A peak on a compact subset of a chart produces a barrier with
constants independent of the peak exponent and regularization scale. -/
theorem peak_barrier (hs : IsCompact S) (sub : S ⊆ (a.e i).target) (hq : q ∈ S)
    (hd : ContinuousOn d S) (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C)
    (size : ∀ y ∈ (a.e i).source, |u.v i y - k.v i y| ≤ r*B)
    {h : (ι → ℂ) → ℂ} (reg : ∀ x ∈ S, ContDiffAt ℂ 2 h ((a.e i).symm x))
    (one : h ((a.e i).symm q) = 1) (hp : 0 < p) (hi : p ≤ 1)
    (decay : ∀ x ∈ S, k.weight i h (c/r) p x ≤
      C * Real.exp (-d x) * k.weight i h (c/r) p q) :
    ∃ v : X → ℝ, a.TwiceOn S v ∧ v q ≤ barrierCost B c C ∧
      ∀ x ∈ S, d x + 1 ≤ v x ∧ u.HessianUpperAt v (barrierCost B c C / r) x ∧
        (u.Smooth → a.SmoothAt v x) := by
  let U := u.v i ∘ (a.e i).symm
  let V := k.v i ∘ (a.e i).symm
  have vb : ContinuousOn V S := (k.smooth i).continuousOn.comp
    ((a.e i).continuousOn_symm.mono sub) (fun _ hx => (a.e i).map_target (sub hx))
  have cv : ContinuousOn (fun x => c/r * V x) S := continuousOn_const.mul vb
  obtain ⟨ε,he,est⟩ := regularize_peak (h := h ∘ (a.e i).symm) (q := q)
    hs hd cv one hp hi hC decay
  let f (y) := Real.log (‖h y‖^2 + ε)
  let g (x : X) := c/r * U x + -p * f ((a.e i).symm x)
  let A := 1 + Real.log (C+1) + 2*c*B
  have cap : c/r ≤ barrierCost B c C / r :=
    div_le_div_of_nonneg_right (le_max_left _ _) hr.le
  obtain ⟨smooth,upper⟩ := u.upper_sub_psh (f := f) sub cap hp.le (g q - A)
    (fun x hx => smooth_log_regularized (reg x hx) he)
    (fun x hx => gram_log_regularized (reg x hx) he)
  refine ⟨fun x => g x - (g q - A),smooth,?_,fun x hx => ⟨?_,upper x hx,?_⟩⟩
  · exact (sub_sub_cancel (g q) A).trans_le (le_max_right _ _)
  · exact barrier_gap (h := h ∘ (a.e i).symm) (U := U) (V := V)
      (q := q) (x := x) hr hc hC he (size _ ((a.e i).map_target (sub hx)))
      (size _ ((a.e i).map_target (sub hq))) (est x hx)
  · intro hu j y hy e
    subst x
    have pot := (hu i).contDiffAt ((a.e i).open_source.mem_nhds ((a.e i).map_target (sub hx)))
    have log : ContDiffAt ℝ ∞ f ((a.e i).symm (a.e j y)) := peak_smooth (reg _ hx) he
    have tr := tr_smooth hy (sub hx)
    exact ((contDiffAt_const.mul (pot.comp y tr)).add
      (contDiffAt_const.mul (log.comp y tr))).sub contDiffAt_const

end ComplexCover.Potential
end Kahler
