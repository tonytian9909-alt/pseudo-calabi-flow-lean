module

public import Kahler.Sobolev.MorreyRadial
public import Kahler.Sobolev.MorreyHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interior Morrey estimates in finite real dimension

The integrals are taken on a compact neighbourhood D of K. Only a
positive margin is used. No extension property of either boundary is
required. All constants are uniform over the functions in a moment ball.
-/
@[expose] public section
noncomputable section
namespace Kahler.Morrey
open Set Metric MeasureTheory

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] (ν : Measure W) [ν.IsAddHaarMeasure]
  {K D U : Set W} {f : W → B} {x y v : W} {q A r δ α : ℝ}

/-- Both q-th powers are bounded separately. -/
def FirstBound (D : Set W) (q A : ℝ) (f : W → B) : Prop :=
  (∫ z in D, ‖f z‖ ^ q ∂ν) ≤ A ∧ (∫ z in D, ‖fderiv ℝ f z‖ ^ q ∂ν) ≤ A

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem fits (sub : cthickening (2*δ) K ⊆ D) (hx : x ∈ K)
    (hv : ‖v‖ ≤ 1) (hr : r ≤ δ) (t : ℝ) (ht : t ∈ Icc 0 r) :
    MapsTo (fun z => x + t • (v + z)) (closedBall (0:W) 1) D := by
  intro z hz
  apply sub
  apply mem_cthickening_of_dist_le _ x _ _ hx
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm]
  exact mul_le_mul ((norm_add_le _ _).trans
    ((add_le_add hv (mem_closedBall_zero_iff.mp hz)).trans_eq one_add_one_eq_two))
    (ht.2.trans hr) ht.1 zero_le_two

def cost (q A : ℝ) := 2 * (mass ν + A) / exponent W q

section
variable (hd : IsCompact D) (ho : IsOpen U) (sub : D ⊆ U) (fit : cthickening (2*δ) K ⊆ D)
  (hq : 1 ≤ q) (hg : 0 < exponent W q) (hf : ContDiffOn ℝ 1 f U) (cap : FirstBound ν D q A f)
include hd ho sub fit hq hg hf cap

theorem compare_center (hx : x ∈ K) (hr : 0 ≤ r) (small : r ≤ δ) :
    ‖mass ν • f x - ballIntegral ν f x r‖ ≤ cost ν q A * r ^ exponent W q := by
  have v : ‖(0 : W)‖ ≤ 1 := by simp
  simpa only [smul_zero, add_zero, cost] using
    compare_integral ν hd ho sub hf hq hg cap.2 hr v (fits fit hx v small)

theorem sup_bound (pos : 0 < δ) (hx : x ∈ K) :
    ‖f x‖ ≤ (cost ν q A * δ ^ exponent W q +
      (mass ν + A) * δ ^ (-(Module.finrank ℝ W : ℝ) / q)) / mass ν := by
  have h := compare_center ν hd ho sub fit hq hg hf cap hx pos.le le_rfl
  have z := fits fit hx (show ‖(0:W)‖ ≤ 1 by simp) le_rfl δ (right_mem_Icc.mpr pos.le)
  simp only [zero_add] at z
  have m := integral_bound ν hd (hf.continuousOn.mono sub) hq cap.1 pos z
  have b := (norm_add_le (mass ν • f x - ballIntegral ν f x δ)
    (ballIntegral ν f x δ)).trans (add_le_add h m)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (mass_pos ν)] at b
  exact (le_div_iff₀' (mass_pos ν)).mpr b

/-- The same translated ball occurs in both comparisons. -/
theorem near_bound (hx : x ∈ K) (hy : y ∈ K) (small : dist x y ≤ δ) :
    ‖f x - f y‖ ≤ 2 * cost ν q A / mass ν * dist x y ^ exponent W q := by
  by_cases e : x = y
  · simp [e, Real.zero_rpow hg.ne']
  let d := dist x y
  have pos : 0 < d := dist_pos.mpr e
  let v := d⁻¹ • (y - x)
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = d⁻¹ • (y-x) from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      ← dist_eq_norm, dist_comm y, inv_mul_cancel₀ pos.ne']
  have h := compare_integral ν hd ho sub hf hq hg cap.2 pos.le hv (fits fit hx hv small)
  rw [show x + d • v = y by rw [show v = d⁻¹ • (y-x) from rfl, smul_inv_smul₀ pos.ne', add_sub_cancel]] at h
  have k := compare_center ν hd ho sub fit hq hg hf cap hy pos.le small
  have b := (norm_sub_le (mass ν • f x - ballIntegral ν f y d)
    (mass ν • f y - ballIntegral ν f y d)).trans (add_le_add h k)
  rw [sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (mass_pos ν),
    show 2 * (mass ν + A) / exponent W q = cost ν q A from rfl, ← two_mul, ← mul_assoc] at b
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (mass_pos ν)).mpr b

end

theorem interior_bound [CompactSpace ↥K] (hk : IsCompact K) (hd : IsCompact D)
    (ho : IsOpen U) (sub : D ⊆ U) (near : K ⊆ interior D)
    (hq : 1 ≤ q) (ha : 0 < α) (gap : α ≤ exponent W q) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : W → B, ContDiffOn ℝ 1 f U → FirstBound ν D q A f →
      ∀ u : Little.Space α ↥K B, (∀ x : K, Little.ev x u = f x) → ‖u‖ ≤ L := by
  obtain ⟨p,hp,h⟩ := hk.exists_cthickening_subset_open isOpen_interior near
  let δ := min 1 (p / 2)
  have pos : 0 < δ := lt_min zero_lt_one (half_pos hp)
  have fit : cthickening (2*δ) K ⊆ D :=
    (cthickening_mono (show 2*δ ≤ p by linarith only [show δ ≤ p / 2 from min_le_right _ _]) K).trans
      (h.trans interior_subset)
  have hg := ha.trans_le gap
  have hm := mass_pos ν
  have c : 0 ≤ cost ν q A := by unfold cost; positivity
  let S := (cost ν q A * δ ^ exponent W q +
      (mass ν + A) * δ ^ (-(Module.finrank ℝ W : ℝ) / q)) / mass ν
  let H := 2 * cost ν q A / mass ν
  have hs : 0 ≤ S := by unfold S; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  refine ⟨_, hs.trans (le_max_left _ (max H (2*S/δ^α))), fun f hf cap u e =>
    norm_le_of_near ha gap pos (min_le_left _ _) hs hh u ?_ ?_⟩
  · intro x
    rw [e]
    exact sup_bound ν hd ho sub fit hq hg hf cap pos x.property
  · intro x y d
    rw [e, e]
    exact near_bound ν hd ho sub fit hq hg hf cap x.property y.property d

end Kahler.Morrey
