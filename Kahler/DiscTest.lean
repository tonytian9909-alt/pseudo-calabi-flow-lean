module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Harmonic comparison implies the Laplacian upper-test condition

Estimate the second-order Taylor error on a whole ball by applying the
mean value inequality to the error in the first differential. On the
complex plane the trace-free part of the quadratic is harmonic. If the
Laplacian is negative, a downward translation of this harmonic polynomial
dominates the test on a small circle but is smaller at its centre.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Filter Metric InnerProductSpace Laplacian
open scoped Topology

section Taylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)

/-- The quadratic with prescribed constant, first differential and
symmetric second differential at the origin. -/
def testQuadratic (z : E) : ℝ := c + (L z + (2 : ℝ)⁻¹ • B z z)

theorem testQuadratic_smooth : ContDiff ℝ 2 (testQuadratic c L B) :=
  contDiff_const.add (L.contDiff.add ((B.contDiff.clm_apply contDiff_id).const_smul _))

theorem testQuadratic_deriv (sym : ∀ z w, B z w = B w z) (z : E) :
    HasFDerivAt (testQuadratic c L B) (L + B z) z := by
  have h := (L.hasFDerivAt.add
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) z)).const_smul (2 : ℝ)⁻¹)).const_add c
  convert h using 1
  · rfl
  ext w
  change L w + B z w = L w + (2 : ℝ)⁻¹ * (B z w + B w z)
  rw [sym w z]
  ring

theorem testQuadratic_second (sym : ∀ z w, B z w = B w z) (z : E) :
    fderiv ℝ (fderiv ℝ (testQuadratic c L B)) z = B := by
  have e : fderiv ℝ (testQuadratic c L B) = fun w => L + B w :=
    funext fun w => (testQuadratic_deriv c L B sym w).fderiv
  rw [e]
  exact (B.hasFDerivAt.const_add L).fderiv

/-- Uniform second-order remainder on small closed balls. -/
theorem testQuadratic_bound {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ closedBall (0 : E) r,
      ‖f z - testQuadratic (f 0) (fderiv ℝ f 0) (fderiv ℝ (fderiv ℝ f) 0) z‖ ≤ ε * r ^ 2 := by
  let A := fderiv ℝ f
  let H := fderiv ℝ A 0
  let Q := testQuadratic (f 0) (A 0) H
  have d : HasFDerivAt A H 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at d
  have near : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℝ f z ∧
      ‖A z - (A 0 + H z)‖ ≤ ε * ‖z‖ := by
    filter_upwards [hf.eventually (by simp), d he] with z hz hd
    exact ⟨hz.differentiableAt (by norm_num), by simpa only [sub_zero, sub_add_eq_sub_sub] using hd⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr h
  have pos : 0 < r := hr
  have inBall := closedBall_subset_ball (x := (0 : E)) h
  have diff (w : E) (hw : w ∈ closedBall 0 r) :
      HasFDerivWithinAt (f - Q) (A w - (A 0 + H w)) (closedBall 0 r) w :=
    ((sub (inBall hw)).1.hasFDerivAt.sub
      (testQuadratic_deriv _ _ _ (hf.isSymmSndFDerivAt (by simp)) w)).hasFDerivWithinAt
  have bd (w : E) (hw : w ∈ closedBall 0 r) : ‖A w - (A 0 + H w)‖ ≤ ε * r :=
    (sub (inBall hw)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_zero_right] using hw) he.le)
  intro z hz
  have cmp := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    diff bd (mem_closedBall_self pos.le) hz
  have h₀ : (f - Q) 0 = 0 := by simp [Q,testQuadratic]
  rw [h₀,sub_zero,sub_zero] at cmp
  rw [sq, ← mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall,dist_zero_right] using hz) (mul_nonneg he.le pos.le))

end Taylor
section Disc

private theorem laplacian_complex (f : ℂ → ℝ) (z : ℂ) :
    Δ f z = fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private theorem harmonic_testQuadratic (c : ℝ) (L : ℂ →L[ℝ] ℝ)
    (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (sym : ∀ z w, B z w = B w z)
    (trace : B 1 1 + B Complex.I Complex.I = 0) (s : Set ℂ) :
    HarmonicOnNhd (testQuadratic c L B) s := by
  intro z _
  refine ⟨(testQuadratic_smooth c L B).contDiffAt, Eventually.of_forall fun w => ?_⟩
  rw [laplacian_complex, testQuadratic_second c L B sym]
  exact trace

theorem disc_test_nonneg {u f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (eq : f 0 = u 0)
    (le : ∀ᶠ z in 𝓝 0, u z ≤ f z)
    (cmp : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ h : ℂ → ℝ, ContinuousOn h (closedBall 0 r) →
      HarmonicOnNhd h (ball 0 r) → (∀ z ∈ sphere 0 r, u z ≤ h z) → u 0 ≤ h 0) :
    0 ≤ Δ f 0 := by
  by_contra! neg
  let ε := -(Δ f 0) / 8
  have he : 0 < ε := div_pos (neg_pos.mpr neg) (by norm_num)
  let H := fderiv ℝ (fderiv ℝ f) 0
  let C : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let B := H + (4 * ε) • C
  have b (z : ℂ) : B z z = H z z + 4 * ε * ‖z‖ ^ 2 := by
    change H z z + 4 * ε * inner ℝ z z = _
    rw [real_inner_self_eq_norm_sq]
  have sym (z w : ℂ) : B z w = B w z := by
    change H z w + 4 * ε * inner ℝ z w = H w z + 4 * ε * inner ℝ w z
    rw [show H z w = H w z from hf.isSymmSndFDerivAt (by simp) z w, real_inner_comm z w]
  have trace : B 1 1 + B Complex.I Complex.I = 0 := by
    rw [b, b, norm_one, Complex.norm_I]
    have lap : Δ f 0 = H 1 1 + H Complex.I Complex.I := laplacian_complex f 0
    unfold ε
    linarith only [lap]
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp le
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))
  obtain ⟨r,⟨hr,hlt⟩,hcmp,rem⟩ := (small.and (cmp.and (testQuadratic_bound hf he))).exists
  let h := testQuadratic (f 0 - ε * r^2) (fderiv ℝ f 0) B
  have bound (z : ℂ) (hz : z ∈ sphere 0 r) : u z ≤ h z := by
    have hz' : z ∈ closedBall 0 r := sphere_subset_closedBall hz
    have norm : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
    refine (sub (closedBall_subset_ball hlt hz')).trans ?_
    have er := (le_abs_self _).trans (rem z hz')
    change f z - testQuadratic (f 0) (fderiv ℝ f 0) H z ≤ ε * r ^ 2 at er
    simp only [h, testQuadratic, b, norm, smul_eq_mul] at er ⊢
    linarith
  have center := hcmp h (testQuadratic_smooth _ _ _).continuous.continuousOn
    (harmonic_testQuadratic _ _ _ sym trace _) bound
  have drop : 0 < ε * r^2 := mul_pos he (sq_pos_of_pos hr)
  simp [h, testQuadratic, ← eq] at center
  exact drop.not_ge center

end Disc
end Kahler
