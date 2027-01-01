module

public import PCF.LCMA.Smoothing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for background balls in Claim 5.8

For fixed positive radius, compactness and full support of the background
volume suffice. The lower bound is independent of the centre and the
function being estimated. No uniform power law in the radius is needed.
-/

@[expose] public section

namespace PCF.LCMA

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)

/-- The same volume function works for every approximant and time. -/
noncomputable def ballVolumeFloor (r : ℝ) : ℝ :=
  ⨅ p : X, μ.real (ball p r)

theorem ballVolumeFloor_le (r : ℝ) (p : X) :
    ballVolumeFloor μ r ≤ μ.real (ball p r) :=
  ciInf_le (f := fun x : X => μ.real (ball x r))
    ⟨0, Set.forall_mem_range.mpr fun _ => ENNReal.toReal_nonneg⟩ p

variable [CompactSpace X] [IsFiniteMeasure μ]

/-- A finite cover by half-radius balls gives a positive uniform lower
bound for the mass of every ball of the original radius. -/
theorem ballVolumeFloor_pos [Nonempty X] [Measure.IsOpenPosMeasure μ]
    {r : ℝ} (hr : 0 < r) : 0 < ballVolumeFloor μ r := by
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ (X := X)).finite_cover_balls (half_pos hr)
  obtain ⟨q, hq⟩ := Set.exists_lower_bound_image s (fun x => μ.real (ball x (r / 2))) hs
  have hqpos : 0 < μ.real (ball q (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ q (half_pos hr)).ne' (measure_ne_top μ _)
  apply hqpos.trans_le
  apply le_ciInf
  intro p
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ p))
  apply (hq x hx).trans
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
  apply ball_subset_ball'
  rw [dist_comm]
  linarith only [mem_ball.mp hpx]

/-- Integrate the pointwise lower bound on the ball, then enlarge the
domain of integration using nonnegativity of the square. -/
theorem ballLower_of_continuous [BorelSpace X] {v : X → ℝ} (hv : Continuous v) :
    BallLower (ballVolumeFloor μ) v (∫ x, (v x) ^ 2 ∂μ) := by
  have hi : Integrable (fun x => v x ^ 2) μ :=
    (hv.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro r _ _ p m hm hball
  have hsq (x : X) (hx : x ∈ ball p r) : m ^ 2 ≤ v x ^ 2 := by
    rw [← sq_abs (v x)]
    exact pow_le_pow_left₀ hm (hball x (by rw [dist_comm]; exact (mem_ball.mp hx).le)) _
  calc
    _ ≤ μ.real (ball p r) * m ^ 2 :=
      mul_le_mul_of_nonneg_right (ballVolumeFloor_le μ r p) (sq_nonneg _)
    _ ≤ ∫ x in ball p r, v x ^ 2 ∂μ := by
      rw [mul_comm]
      exact setIntegral_ge_of_const_le_real measurableSet_ball (measure_ne_top μ _)
        hsq hi.integrableOn
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg (v x))

/-- The positive volume function and the BallLower field of ScaleBounds. -/
theorem exists_ballLower [Nonempty X] [BorelSpace X] [Measure.IsOpenPosMeasure μ] :
    ∃ vol : ℝ → ℝ, (∀ r : ℝ, 0 < r → r ≤ 1 → 0 < vol r) ∧
      ∀ v : X → ℝ, Continuous v → BallLower vol v (∫ x, (v x) ^ 2 ∂μ) :=
  ⟨ballVolumeFloor μ, fun _ hr _ => ballVolumeFloor_pos μ hr,
    fun _ hv => ballLower_of_continuous μ hv⟩

end PCF.LCMA
