module

public import Kahler.ChartArea
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Lower mass of an interior coordinate ball

The scalar comparison constant is fixed by the background volume, the
reciprocal chart densities on the closed unit balls and the Haar mass
of one unit ball. No covering property of the unit balls is required.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Metric MeasureTheory

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MetricSpace X]

theorem unit_density_lower {a : ComplexCover I κ X} (b : a.Potential)
    (inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, ∀ z ∈ closedBall 0 1, 1 ≤ m * b.density i z := by
  have cap (i : κ) : BddAbove ((fun y => (b.density i y)⁻¹) '' closedBall 0 1) :=
    (isCompact_closedBall _ _).bddAbove_image
      (((b.continuous_density i).mono (inside i)).inv₀
        (fun y hy => (b.density_pos i y (inside i hy)).ne'))
  choose M upper using cap
  obtain ⟨R,hr⟩ := (finite_range M).bddAbove
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),fun i z hz => ?_⟩
  apply (inv_le_iff_one_le_mul₀ (b.density_pos i z (inside i hz))).mp
  exact (upper i (mem_image_of_mem _ hz)).trans
    ((hr (mem_range_self i)).trans (le_max_right _ _))

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]

/-- A set containing the image of an interior ball has at least its
Euclidean volume up to a fixed factor, in real dimension twice the
complex dimension. -/
theorem chart_ball_measure {a : ComplexCover I κ X} (b : a.Potential)
    (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
    (inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ i (y : I → ℂ) (r : ℝ), 0 < r → ball y r ⊆ ball 0 1 →
      ∀ s : Set X, MeasurableSet s → MapsTo (a.e i) (ball y r) s →
        r ^ (2 * Fintype.card I) ≤ C * (b.probability ν).real s := by
  obtain ⟨L,hl,area⟩ := b.area_le ν
  obtain ⟨m,hm,lower⟩ := b.unit_density_lower inside
  have vol : 0 < ν.real (ball (0 : I → ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨_,mul_pos (inv_pos.mpr vol) (mul_pos hl hm),fun i y r hr sub s hs maps => ?_⟩
  have inner := sub.trans ball_subset_closedBall
  have src := inner.trans (inside i)
  have cmp := area i (ball y r) isOpen_ball src m hm (fun z hz => lower i z (inner hz)) s hs
  have dim : Module.finrank ℝ (I → ℂ) = 2 * Fintype.card I := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  rw [measureReal_def, Measure.map_apply_of_aemeasurable
    (((a.e i).continuousOn.mono src).aemeasurable measurableSet_ball) hs,
    Measure.restrict_apply' measurableSet_ball, inter_eq_self_of_subset_right maps,
    ν.addHaar_ball_of_pos y hr, dim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at cmp
  rw [mul_assoc, le_inv_mul_iff₀ vol, mul_comm]
  exact cmp

/-- A uniform pointwise lower bound on an interior ball costs L² mass. -/
theorem chart_mass {n : ℕ} {a : ComplexCover (Fin n) κ X} (b : a.Potential)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (inside : ∀ i, closedBall 0 1 ⊆ (a.e i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → ℝ, Continuous v → ∀ i (y : Fin n → ℂ) (r p : ℝ),
      0 < r → 0 ≤ p → ball y r ⊆ ball 0 1 →
      (∀ z ∈ ball y r, p ≤ |v (a.e i z)|) →
      p ^ 2 * r ^ (2 * n) ≤ C * ∫ x, (v x) ^ 2 ∂b.probability ν := by
  obtain ⟨C,hc,mass⟩ := b.chart_ball_measure ν inside
  refine ⟨C,hc.le,fun v cv i y r p hr hp sub lower => ?_⟩
  have reg : Continuous (fun x => (v x) ^ 2) := cv.pow 2
  have cmp := mass i y r hr sub {x | p ^ 2 ≤ (v x) ^ 2}
    (isClosed_le continuous_const reg).measurableSet (fun z hz =>
      (pow_le_pow_left₀ hp (lower z hz) 2).trans_eq (sq_abs _))
  rw [Fintype.card_fin] at cmp
  apply (mul_le_mul_of_nonneg_left cmp (sq_nonneg p)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => sq_nonneg (v x))
    (reg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (p ^ 2)) hc.le

end Kahler.ComplexCover.Potential
