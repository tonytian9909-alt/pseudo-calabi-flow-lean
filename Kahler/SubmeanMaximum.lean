module

public import Kahler.CapacityAffine
public import Kahler.SubmeanBall
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Strong maximum principle for bounded disc submeans

At an interior maximum the mean fills the entire upper bound. Upper
semicontinuity makes the resulting almost everywhere equality pointwise
in the interior. Connectedness then propagates the maximum.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Filter
open scoped Topology

/-- A point where a bounded integrand falls strictly below its upper
bound cannot lie in the interior if the integral attains that bound. -/
theorem le_of_integral_max {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {S : Set X} {f : X → ℝ} {C : ℝ} {x : X}
    (fin : μ S ≠ ⊤) (hi : IntegrableOn f S μ) (bd : ∀ᵐ y ∂μ.restrict S, f y ≤ C)
    (full : (∫ _ in S, C ∂μ) ≤ ∫ y in S, f y ∂μ)
    (hx : S ∈ 𝓝 x) (usc : UpperSemicontinuousAt f x) : C ≤ f x := by
  have hc : IntegrableOn (fun _ => C) S μ := integrableOn_const fin
  have eq := (integral_eq_iff_of_ae_le hi hc bd).mp
    ((integral_mono_ae hi hc bd).antisymm full)
  by_contra! small
  have bad := ae_iff.mp (ae_imp_of_ae_restrict eq)
  apply (μ.measure_pos_of_mem_nhds (x := x) (s := {y | ¬ (y ∈ S → f y = C)}) ?_).ne' bad
  filter_upwards [hx, usc C small] with y hy hy' using fun h => hy'.ne (h hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {Ω : Set E} {u : E → ℝ}

theorem CircleSubmeanOn.eq_one_on_ball (p : CircleSubmeanOn Ω u)
    (usc : UpperSemicontinuous u) (bd : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    {x : E} {r : ℝ} (hr : 0 < r) (inside : closedBall x r ⊆ Ω) (hx : u x = 1) :
    ∀ y ∈ ball x r, u y = 1 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let ν : Measure E := Measure.addHaar
  have mean := p.le_ball_mean ν usc.measurable bd hr inside
  have pos : 0 < ν.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos ν x hr).ne' measure_closedBall_lt_top.ne
  rw [hx,setAverage_eq,integral_closedBall_sub,← ν.addHaar_real_closedBall_center x,
    smul_eq_mul,le_inv_mul_iff₀ pos,← smul_eq_mul,← setIntegral_const] at mean
  have hi : IntegrableOn u (closedBall x r) ν := by
    apply IntegrableOn.of_bound measure_closedBall_lt_top usc.measurable.aestronglyMeasurable 1
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bd y).1]
      exact (bd y).2
  intro y hy
  exact (bd y).2.antisymm (le_of_integral_max measure_closedBall_lt_top.ne hi
    (ae_of_all _ fun z => (bd z).2)
    mean (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall) (usc y))

/-- One strict inequality rules out all interior maxima at the upper bound. -/
theorem CircleSubmeanOn.lt_one (p : CircleSubmeanOn Ω u) (op : IsOpen Ω)
    (conn : IsPreconnected Ω) (usc : UpperSemicontinuous u)
    (bd : ∀ x, u x ∈ Icc (0 : ℝ) 1) (ne : ∃ x ∈ Ω, u x < 1) :
    ∀ x ∈ Ω, u x < 1 := by
  let S := Ω ∩ {x | u x = 1}
  have os : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx.1)
    exact mem_of_superset (ball_mem_nhds x hr) fun y hy =>
      ⟨inside (ball_subset_closedBall hy),p.eq_one_on_ball usc bd hr inside hx.2 y hy⟩
  obtain ⟨y,hy,small⟩ := ne
  have sub : Ω ⊆ u ⁻¹' Iio 1 := by
    refine conn.subset_left_of_subset_union (usc.isOpen_preimage 1) os
      (disjoint_left.mpr fun _ h k => (show _ < (1:ℝ) from h).ne k.2) ?_ ⟨y,hy,small⟩
    intro z hz
    exact (bd z).2.lt_or_eq.imp id fun h => ⟨hz,h⟩
  exact fun _ hx => sub hx

namespace InverseCapacity

/-- Shift to the unit interval before extending. Values outside Ω play
no role in any of the closed balls used for the strong maximum principle. -/
theorem psh.strict_negative {h : Ω → ℝ} (hp : psh Ω h) (op : IsOpen Ω) (conn : IsConnected Ω)
    (bd : ∀ x, h x ∈ Icc (-1 : ℝ) 0) (ne : ∃ x, h x < 0) : ∀ x, h x < 0 := by
  obtain ⟨usc,bound,sub⟩ := (hp.capacityTest_add_one bd).extension_properties op
  obtain ⟨x,hx⟩ := ne
  have lt := sub.lt_one op conn.isPreconnected usc bound
    ⟨x,x.property,by simpa only [extension_coe, add_lt_iff_neg_right] using hx⟩
  exact fun y => by simpa only [extension_coe, add_lt_iff_neg_right] using lt y y.property

end InverseCapacity
end Kahler
