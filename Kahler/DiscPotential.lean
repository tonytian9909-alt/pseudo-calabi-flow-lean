module

public import Kahler.DiscCutoff
public import Kahler.DiscMean
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A disc estimate by a logarithmic potential

The upper bound for the mass of the localized Laplacian is fixed by
the centre value before the subharmonic function is chosen. Only the
regularization scale depends on its modulus of continuity.
-/
@[expose] public section
noncomputable section
namespace Kahler.Disc
open MeasureTheory Metric Set InnerProductSpace Laplacian
open scoped Topology

local notation "K" => closedBall (0 : ℂ) 3
local notation "K₁" => closedBall (0 : ℂ) 1
local notation "T" => closedBall (0 : ℂ) 4

def density (u : ℂ → ℝ) (y : ℂ) : ℝ := Δ u y * cutoff y

private theorem sub : K ⊆ T := closedBall_subset_closedBall (by norm_num)

variable {u : ℂ → ℝ} {B D : ℝ}
  (reg : ∀ z ∈ T, ContDiffAt ℝ 2 u z)
  (lap : ∀ z ∈ T, 0 ≤ Δ u z)
  (top : ∀ z ∈ T, u z ≤ 0)
  (low : -B ≤ u 0)

include reg in
theorem density_continuous : ContinuousOn (density u) K :=
  ((continuousOn_disc_laplacian reg).mono sub).mul cutoff.continuous.continuousOn

include lap in
theorem density_nonneg (z : ℂ) (hz : z ∈ K) : 0 ≤ density u z :=
  mul_nonneg (lap z (sub hz)) cutoff.nonneg

include reg in
private theorem parts {g : ℂ → ℝ} (hg : ContDiff ℝ 2 g) (supp : tsupport g ⊆ K) :
    (∫ y in K, u y * Δ g y) = ∫ y in K, Δ u y * g y := by
  apply disc_integral_parts (U := ball (0 : ℂ) 4) isOpen_ball
    (fun z hz => reg z (ball_subset_closedBall hz)) hg _ _ supp
  · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) supp
  · exact supp.trans (closedBall_subset_ball (by norm_num))

include reg lap top low in
theorem density_mass_le (hD : 0 < D) (bound : ∀ y ∈ K, |Δ (cutoff : ℂ → ℝ) y| ≤ D) :
    (∫ y in K, density u y) ≤ D * (volume.real K * B) := by
  have c : ContinuousOn u K := fun z hz => (reg z (sub hz)).continuousAt.continuousWithinAt
  have d := continuousOn_disc_laplacian (u := cutoff) (S := K) fun _ _ => cutoff.contDiffAt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (disc_mass_le reg lap low) hD.le)
  unfold density
  rw [← parts reg (g := cutoff) cutoff.contDiff support_cutoff.subset, ← integral_const_mul]
  refine setIntegral_mono_on ((c.mul d).integrableOn_compact (isCompact_closedBall _ _))
    ((continuousOn_const.mul c.neg).integrableOn_compact (isCompact_closedBall _ _))
    measurableSet_closedBall fun y hy => ?_
  have h := mul_le_mul_of_nonpos_left (abs_le.mp (bound y hy)).1 (top y (sub hy))
  linarith only [h]

include reg in
private theorem test_identity (x : ℂ) {r : ℝ} (hr : 0 < r) (D : ℝ) :
    (∫ y in K, -u y * (Δ (test x r) y + D)) =
      (∫ y in K, density u y * -logKernel x (r^2) y) + D * ∫ y in K, -u y := by
  have c : ContinuousOn u K := fun z hz => (reg z (sub hz)).continuousAt.continuousWithinAt
  have d := continuousOn_disc_laplacian (u := test x r) (S := K)
    fun _ _ => (test_smooth x hr).contDiffAt
  have e (y : ℂ) : -u y * (Δ (test x r) y + D) =
      -(u y * Δ (test x r) y) + D * -u y := by ring
  simp only [e]
  rw [integral_add (f := fun y => -(u y * Δ (test x r) y)) (g := fun y => D * -u y)
    ((c.mul d).neg.integrableOn_compact (isCompact_closedBall _ _))
    ((continuousOn_const.mul c.neg).integrableOn_compact (isCompact_closedBall _ _)),
    integral_const_mul,integral_neg (f := fun y => u y * Δ (test x r) y),
    parts reg (test_smooth x hr) (support_test x r),← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [density,test,Pi.mul_apply]
  ring


private theorem inside {x : ℂ} (hx : x ∈ K₁) {r : ℝ} (small : r < 1) :
    closedBall x r ⊆ K := by
  intro y hy
  have a := dist_triangle y x 0
  exact mem_closedBall.mpr (by
    linarith only [a,mem_closedBall.mp hy,mem_closedBall.mp hx,small])

include reg top in
private theorem test_lower (hD : 0 < D)
    (bound : ∀ y ∈ K, ∀ x ∈ K₁, ∀ r : ℝ, 0 < r → r < 1 → -D ≤ Δ (test x r) y)
    {x : ℂ} (hx : x ∈ K₁) {r : ℝ} (hr : 0 < r) (small : r < 1)
    (near : ∀ y ∈ closedBall x r, u y - u x ≤ 1) :
    volume.real K₁ / 2 * (-u x - 1) ≤ ∫ y in K, -u y * (Δ (test x r) y + D) := by
  have c : ContinuousOn u K := fun z hz => (reg z (sub hz)).continuousAt.continuousWithinAt
  have d := continuousOn_disc_laplacian (u := test x r) (S := K)
    fun _ _ => (test_smooth x hr).contDiffAt
  let f y := -u y * (Δ (test x r) y + D)
  have int : IntegrableOn f K volume :=
    (c.neg.mul (d.add continuousOn_const)).integrableOn_compact (isCompact_closedBall _ _)
  have pos : ∀ᵐ y ∂volume.restrict K, 0 ≤ f y := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact mul_nonneg (neg_nonneg.mpr (top _ (sub hy)))
      (neg_le_iff_add_nonneg.mp (bound y hy x hx r hr small))
  have inc := inside hx small
  have lower (y) (hy : y ∈ closedBall x r) : (-u x - 1) * (1/(2*r^2)) ≤ f y := by
    have z : 0 ≤ -u y := neg_nonneg.mpr (top y (sub (inc hy)))
    have e : -u x - 1 ≤ -u y := by linarith only [near y hy]
    exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1/(2*r^2))).trans
      (mul_le_mul_of_nonneg_left ((laplacian_near hx hr small hy).trans
        (le_add_of_nonneg_right hD.le)) z)
  have m := setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    (int.mono_set inc) measurableSet_closedBall lower
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall' volume x hr.le,
    Complex.finrank_real_complex] at m
  refine le_trans ?_ (m.trans (setIntegral_mono_set int pos (Filter.Eventually.of_forall inc)))
  field_simp
  exact le_of_eq (by ring)


include reg lap top low in
/-- One regularization radius works simultaneously for all poles. -/
theorem potential_bound (hD : 0 < D)
    (bound : ∀ y ∈ K, ∀ x ∈ K₁, ∀ r : ℝ, 0 < r → r < 1 → -D ≤ Δ (test x r) y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, volume.real K₁ / 2 * (-u x - 1) ≤
      (∫ y in K, density u y * -logKernel x δ y) + D * (volume.real K * B) := by
  have c : ContinuousOn u K := fun z hz => (reg z (sub hz)).continuousAt.continuousWithinAt
  obtain ⟨d,hd,osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous c) 1 zero_lt_one
  obtain ⟨r,hr,s⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨rd,small⟩ := lt_min_iff.mp s
  refine ⟨r^2,sq_pos_of_pos hr,fun x hx => ?_⟩
  have near (y) (hy : y ∈ closedBall x r) : u y - u x ≤ 1 := by
    have m := osc y (inside hx small hy) x (closedBall_subset_closedBall (by norm_num) hx)
      ((mem_closedBall.mp hy).trans_lt rd)
    rw [Real.dist_eq] at m
    exact (le_abs_self _).trans m.le
  refine (test_lower reg top hD bound hx hr small near).trans ?_
  rw [test_identity reg x hr D]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (disc_mass_le reg lap low) hD.le)

end Kahler.Disc
