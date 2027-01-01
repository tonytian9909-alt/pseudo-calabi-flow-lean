module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interior evaluation for holomorphic maps at every positive exponent

Maximize boundary distance to the power d times ‖f‖^b. On a ball around
a maximizer the Schwarz lemma then bounds the loss in ‖f‖ by a factor two.
The volume of this ball cancels the distance factor exactly when d is the
real dimension. No convexity of the power, or choice of Euclidean norm,
is needed.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x y : E} {r b : ℝ}

/-- A relative bound on a ball gives a lower bound on a smaller ball. -/
private theorem schwarz_lower {D : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball y (r / 2)))
    (up : ∀ z ∈ ball y (r / 2), ‖f z‖ ≤ D * ‖f y‖)
    {z : E} (hz : z ∈ ball y (r / (4 * (D + 1)))) :
    ‖f y‖ ≤ 2 * ‖f z‖ := by
  have m : MapsTo f (ball y (r / 2)) (closedBall (f y) ((D + 1) * ‖f y‖)) := by
    intro w hw
    rw [mem_closedBall, add_mul, one_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add_left (up w hw) _)
  have sub : ball y (r / (4 * (D + 1))) ⊆ ball y (r / 2) :=
    ball_subset_ball (div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith))
  have diff : dist (f z) (f y) ≤ ‖f y‖ / 2 := calc
    _ ≤ (D + 1) * ‖f y‖ / (r / 2) * dist z y :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hd m (sub hz)
    _ ≤ (D + 1) * ‖f y‖ / (r / 2) * (r / (4 * (D + 1))) :=
      mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity)
    _ = ‖f y‖ / 2 := by field_simp; ring
  linarith [neg_le_abs (‖f z‖ - ‖f y‖), abs_norm_sub_norm_le (f z) (f y),
    dist_eq_norm_sub (f z) (f y)]

section
variable [ProperSpace E]

/-- Locate a ball of controlled relative mass. Its radius may depend on f. -/
private theorem holomorphic_mass_ball {d : ℕ} (hd : 0 < d) (hb : 0 < b) (hr : 0 < r)
    (reg : ∀ z ∈ closedBall x r, DifferentiableAt ℂ f z) (hx : f x ≠ 0) :
    let L := 4 * (((2 : ℝ)^d) ^ b⁻¹ + 1)
    ∃ y : E, ∃ ρ : ℝ, 0 < ρ ∧ ball y ρ ⊆ closedBall x r ∧
      ∀ z ∈ ball y ρ, r ^ d * ‖f x‖ ^ b ≤ ρ ^ d * (L ^ d * 2 ^ b * ‖f z‖ ^ b) := by
  let D := ((2 : ℝ)^d) ^ b⁻¹
  let L := 4 * (D + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  let P (z : E) := (r - dist z x) ^ d * ‖f z‖ ^ b
  have cf : ContinuousOn f (closedBall x r) := fun z hz =>
    (reg z hz).continuousAt.continuousWithinAt
  have cp : ContinuousOn P (closedBall x r) :=
    (((continuous_const.sub (continuous_id.dist continuous_const)).pow d).continuousOn).mul
      (cf.norm.rpow_const (fun _ _ => Or.inr hb.le))
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ cp
  let δ := r - dist y x
  have top : r ^ d * ‖f x‖ ^ b ≤ δ ^ d * ‖f y‖ ^ b := by
    simpa [P,δ] using (show P x ≤ P y from hm (mem_closedBall_self hr.le))
  have pos : 0 < δ := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (mem_closedBall.mp hy)) ?_
    intro h
    have hx' := norm_pos_iff.mpr hx
    have hp : 0 < δ ^ d * ‖f y‖ ^ b := lt_of_lt_of_le (by positivity) top
    rw [← show 0 = δ from h,zero_pow hd.ne',zero_mul] at hp
    exact lt_irrefl _ hp
  have near (z : E) (hz : z ∈ ball y (δ / 2)) : δ / 2 ≤ r - dist z x := by
    have triangle := dist_triangle z y x
    rw [mem_ball] at hz
    unfold δ at *
    linarith
  have sub : ball y (δ / 2) ⊆ closedBall x r := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [near z hz])
  have up (z) (hz : z ∈ ball y (δ / 2)) : ‖f z‖ ≤ D * ‖f y‖ := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hb).mp
    rw [Real.mul_rpow hD (norm_nonneg _), show D ^ b = 2 ^ d from
      Real.rpow_inv_rpow (by positivity) hb.ne']
    apply le_of_mul_le_mul_left _ (pow_pos (half_pos pos) d)
    calc
      _ ≤ P z := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (half_pos pos).le (near z hz) d) (by positivity)
      _ ≤ P y := hm (sub hz)
      _ = (δ / 2) ^ d * (2 ^ d * ‖f y‖ ^ b) := by
        change δ ^ d * ‖f y‖ ^ b = _
        rw [div_pow]
        field_simp
  have small : ball y (δ / L) ⊆ ball y (δ / 2) :=
    ball_subset_ball (div_le_div_of_nonneg_left pos.le (by norm_num) (by unfold L; linarith))
  refine ⟨y,δ / L,div_pos pos hL,small.trans sub,?_⟩
  intro z hz
  have diff : DifferentiableOn ℂ f (ball y (δ / 2)) :=
    fun w hw => (reg w (sub hw)).differentiableWithinAt
  have low := Real.rpow_le_rpow (norm_nonneg _) (schwarz_lower hD pos diff up hz) hb.le
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at low
  refine top.trans ((mul_le_mul_of_nonneg_left low (pow_pos pos d).le).trans_eq ?_)
  change _ = (δ / L) ^ d * (L ^ d * 2 ^ b * ‖f z‖ ^ b)
  rw [div_pow]
  field_simp

end

/-- Loss from shrinking the ball in Schwarz's lemma. In particular it
is not asserted to stay bounded as b tends to zero. -/
noncomputable def interiorFactor (d : ℕ) (b : ℝ) : ℝ :=
  (4 * (((2 : ℝ)^d) ^ b⁻¹ + 1)) ^ d * 2 ^ b

theorem interiorFactor_pos (d : ℕ) (b : ℝ) : 0 < interiorFactor d b := by
  unfold interiorFactor
  positivity

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

/-- A weighted Lᵇ bound controls evaluation on every interior ball.
The dimension is real. The quantity on the left records the Haar normalization. -/
theorem holomorphic_interior (ν : Measure E) [ν.IsAddHaarMeasure]
    {U : Set E} {w : E → ℝ} {c : ℝ} (hU : MeasurableSet U) (hb : 0 < b) (hc : 0 < c)
    (hw : ∀ z ∈ U, c ≤ w z) (hr : 0 < r) (sub : closedBall x r ⊆ U)
    (reg : ∀ z ∈ U, DifferentiableAt ℂ f z)
    (hi : IntegrableOn (fun z => ‖f z‖ ^ b * w z) U ν) :
    ν.real (ball (0 : E) 1) * (c * (r ^ Module.finrank ℝ E * ‖f x‖ ^ b)) ≤
      interiorFactor (Module.finrank ℝ E) b * ∫ z in U, ‖f z‖ ^ b * w z ∂ν := by
  let := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let A := interiorFactor d b
  have ha : 0 < A := interiorFactor_pos _ _
  let G (z : E) := ‖f z‖ ^ b * w z
  have nn : 0 ≤ᵐ[ν.restrict U] G := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hc.le.trans (hw z hz))
  by_cases hx : f x = 0
  · rw [hx,norm_zero,Real.zero_rpow hb.ne',mul_zero,mul_zero,mul_zero]
    exact mul_nonneg ha.le (integral_nonneg_of_ae nn)
  obtain ⟨y,ρ,hρ,small,low⟩ := holomorphic_mass_ball
    (show 0 < d from Module.finrank_pos) hb hr (fun z hz => reg z (sub hz)) hx
  let B := ball y ρ
  have incl := small.trans sub
  let M := c * (r ^ d * ‖f x‖ ^ b)
  have bound (z) (hz : z ∈ B) : M ≤ ρ ^ d * A * G z := calc
    _ ≤ c * (ρ ^ d * (A * ‖f z‖ ^ b)) := mul_le_mul_of_nonneg_left (low z hz) hc.le
    _ ≤ w z * (ρ ^ d * (A * ‖f z‖ ^ b)) :=
      mul_le_mul_of_nonneg_right (hw z (incl hz)) (by positivity)
    _ = _ := by unfold G; ring
  have int : IntegrableOn G B ν := hi.mono_set incl
  have cmp := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    (int.const_mul (ρ ^ d * A)) measurableSet_ball bound
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,measureReal_def,
    ν.addHaar_ball_of_pos y hρ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at cmp
  apply le_of_mul_le_mul_left _ (pow_pos hρ d)
  calc
    _ = ρ ^ d * ν.real (ball (0 : E) 1) * M := (mul_assoc _ _ _).symm
    _ ≤ ρ ^ d * A * ∫ z in B, G z ∂ν := cmp
    _ ≤ ρ ^ d * A * ∫ z in U, G z ∂ν := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi nn (Filter.Eventually.of_forall incl)) (by positivity)
    _ = _ := mul_assoc _ _ _

end Kahler
