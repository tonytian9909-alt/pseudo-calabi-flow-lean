module

public import PCF.LCMA.HeatScales
public import Kahler.DyadicVolume
public import Mathlib.MeasureTheory.Measure.Real

/-! # Heat-scale volume comparison and change of center

Only the unit-radius rough comparison is iterated in (3.1a).
Consequently the power and the upper time threshold in (4.3)
are independent of the outer radius.
-/
@[expose] public section
namespace PCF.LCMA
open MeasureTheory

variable {H X : Type*} [MeasurableSpace X]

/-- The fixed-scale volume growth from Claim 2.6, in the reference measure. -/
def BallGrowth (d : Family H X) (μ : Measure X) (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧ ∀ h, (∀ x, |d.F h x| ≤ B) →
    ∀ r, 0 < r → r ≤ 1 → ∀ z,
      μ.real {y | δ h r z y < R} ≤ K * μ.real {y | δ h r z y < 1}

variable {δ : H → ℝ → X → X → ℝ} {d : Family H X} {B : ℝ}
  {μ : Measure X} [IsFiniteMeasure μ]

/-- Recenter the outer ball at any of its points, paying for a single
radius enlargement from R to 2R. -/
theorem BallGrowth.shift (grow : BallGrowth d μ B δ)
    (dist : ∀ h, (∀ x, |d.F h x| ≤ B) → HeatDistance (δ h) 1) (R : ℝ) (hr : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ 1 →
      ∀ z, ∀ y ∈ {x | δ h r z x < R},
        μ.real {x | δ h r z x < R} ≤ K * μ.real {x | δ h r y x < 1} := by
  obtain ⟨K,hK,upper⟩ := grow (2*R) (one_le_mul_of_one_le_of_one_le one_le_two hr)
  refine ⟨K,hK,?_⟩
  intro h hf r hs hi z y hy
  refine (measureReal_mono ?_).trans (upper h hf r hs hi y)
  intro x hx
  change δ h r y x < 2 * R
  rw [two_mul]
  refine ((dist h hf).triangle r hs hi y z x).trans_lt (add_lt_add ?_ hx)
  rw [(dist h hf).symm r hs hi y z]
  exact hy

variable [MetricSpace X] [Nonempty X]

/-- Tian–Zheng (3.1a), centered at a fixed point. -/
theorem UniformHeat.unit_volume (heat : UniformHeat d B δ) (grow : BallGrowth d μ B δ) :
    ∃ N T c : ℝ, 0 < N ∧ 0 < T ∧ T ≤ 1 ∧ 0 < c ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T →
        ∀ t, 0 < t → t ≤ r → ∀ y,
          c * (t/r)^N * μ.real {x | δ h r y x < 1} ≤ μ.real {x | δ h t y x < 1} := by
  obtain ⟨K,T,hK,hT,hT₁,rough⟩ := heat.rough 1 le_rfl
  obtain ⟨C,hC,upper⟩ := grow K hK
  obtain ⟨N,c,hN,hc,power⟩ := Kahler.dyadic_volume hC
  refine ⟨N,T,c,hN,hT,hT₁,hc,?_⟩
  intro h hf r hr hrT t ht htr y
  let V (s : ℝ) := μ.real {x | δ h s y x < 1}
  refine power V T (fun _ _ _ => measureReal_nonneg) ?_ r hr hrT t ht htr
  intro a ha haT s hs hsa has
  refine (measureReal_mono ?_).trans (upper h hf s hs (hsa.trans (haT.trans hT₁)) y)
  intro x hx
  exact rough h hf s hs (hsa.trans haT) a ha (haT.trans hT₁) has y x hx

/-- Tian–Zheng (4.3). The outer ball is centered at z and the smaller
unit ball at scale t is centered at the arbitrary point y inside it. -/
theorem UniformHeat.volume (heat : UniformHeat d B δ) (grow : BallGrowth d μ B δ) :
    ∃ N T : ℝ, 0 < N ∧ 0 < T ∧ T ≤ 1 ∧ ∀ R : ℝ, 1 ≤ R → ∃ D : ℝ, 0 < D ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ z,
        ∀ t : ℝ, 0 < t → t ≤ r → ∀ y ∈ {x | δ h r z x < R},
          D * (t/r)^N * μ.real {x | δ h r z x < R} ≤ μ.real {x | δ h t y x < 1} := by
  obtain ⟨N,T,c,hN,hT,hT₁,hc,power⟩ := heat.unit_volume grow
  obtain ⟨_,_,dist,_⟩ := heat
  refine ⟨N,T,hN,hT,hT₁,?_⟩
  intro R hR
  obtain ⟨K,hK,shift⟩ := grow.shift dist R hR
  refine ⟨c/K,div_pos hc hK,?_⟩
  intro h hf r hr hrT z t ht htr y hy
  refine le_trans ?_ (power h hf r hr hrT t ht htr y)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hK, mul_assoc _ _ K, mul_comm _ K]
  exact mul_le_mul_of_nonneg_left (shift h hf r hr (hrT.trans hT₁) z y hy)
    (mul_nonneg hc.le (Real.rpow_nonneg (div_pos ht hr).le _))

end PCF.LCMA
