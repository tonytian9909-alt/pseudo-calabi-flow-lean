module

public import Kahler.Pluripotential.PSHSubmean
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Harmonic comparison for upper semicontinuous boundary data

Approximate a bounded trace from above by Lipschitz majorants. Pointwise
convergence on the boundary suffices for the circle average, and no
regularity of the trace away from the boundary is required.
-/
@[expose] public section
namespace Kahler
open Set Metric Real Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal

/-- The supremum of the cones of slope n majorizes the data. The
bounds and pointwise convergence are required on the given set only. -/
theorem continuous_majorants {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (ne : s.Nonempty) {f : E → ℝ} (usc : UpperSemicontinuousOn f s)
    {C : ℝ} (bd : ∀ x ∈ s, |f x| ≤ C) :
    ∃ g : ℕ → E → ℝ, (∀ j, Continuous (g j)) ∧
      (∀ j x, x ∈ s → f x ≤ g j x ∧ |g j x| ≤ C) ∧
      ∀ x ∈ s, Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
  let : Nonempty s := ne.to_subtype
  let h (j : ℕ) (x : E) (y : s) := f y - (j:ℝ) * dist y.val x
  let g (j : ℕ) (x : E) := ⨆ y, h j x y
  have bound (j x) (y : s) : h j x y ≤ C :=
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).trans
      (abs_le.mp (bd y y.property)).2
  have below (j x) (y : s) : h j x y ≤ g j x :=
    le_ciSup (f := h j x) ⟨C, forall_mem_range.mpr (bound j x)⟩ y
  have major (j x) (hx : x ∈ s) : f x ≤ g j x := by simpa [h] using below j x ⟨x,hx⟩
  have diff (j : ℕ) (x y : E) : g j x ≤ g j y + (j:ℝ) * dist x y := by
    refine ciSup_le fun z => ?_
    have d := mul_le_mul_of_nonneg_left (dist_triangle z.val x y) (Nat.cast_nonneg (α := ℝ) j)
    rw [mul_add] at d
    have b := below j y z
    unfold h at b ⊢
    linarith only [b,d]
  refine ⟨g,?_,fun j x hx => ⟨major j x hx,abs_le.mpr
    ⟨(abs_le.mp (bd x hx)).1.trans (major j x hx),ciSup_le (bound j x)⟩⟩,?_⟩
  · intro j
    suffices LipschitzWith (j : ℝ≥0) (g j) from this.continuous
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq,NNReal.coe_natCast,abs_le]
    have b := diff j y x
    rw [dist_comm y x] at b
    constructor <;> linarith only [b,diff j x y]
  intro x hx
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun j => ha.trans_le (major j x hx),?_⟩
  intro b hb
  obtain ⟨a,ha,ab⟩ := exists_between hb
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (usc x hx a ha))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((C-a)/r))] with j hj
  refine lt_of_le_of_lt (ciSup_le fun y => ?_) ab
  by_cases hy : dist y.val x < r
  · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).trans
      (near _ (mem_ball.mpr hy) y.property).le
  have large := ((div_le_iff₀ hr).mp hj).trans
    (mul_le_mul_of_nonneg_left (not_lt.mp hy) (Nat.cast_nonneg _))
  unfold h
  linarith only [large,(abs_le.mp (bd y y.property)).2]

/-- A bounded upper semicontinuous trace may be tested against the
same entire harmonic majorants as continuous boundary data. -/
theorem disc_compare_submean_of_usc {f : ℂ → ℝ} {r C : ℝ} (hr : 0 < r)
    (usc : UpperSemicontinuousOn f (sphere 0 r))
    (bd : ∀ z ∈ sphere 0 r, |f z| ≤ C)
    (cmp : ∀ H : ℂ → ℝ, HarmonicOnNhd H univ →
      (∀ z ∈ sphere 0 r, f z ≤ H z) → f 0 ≤ H 0) :
    f 0 ≤ circleAverage f 0 r := by
  classical
  have edge (t : ℝ) : circleMap 0 r t ∈ sphere (0:ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' 0 r t
  obtain ⟨g,cont,bound,lim⟩ := continuous_majorants ⟨_,edge 0⟩ usc bd
  have lower (j : ℕ) : f 0 ≤ circleAverage (g j) 0 r := by
    let w := (sphere (0:ℂ) r).piecewise (g j) (fun _ => f 0)
    have eq : EqOn w (g j) (sphere 0 r) := fun z hz => by simp only [w,piecewise,ite_eq_left hz]
    have zero : w 0 = f 0 := by simp [w,hr.ne]
    have test := disc_compare_submean hr ((cont j).continuousOn.congr eq)
      (fun H harm major => zero.trans_le <| cmp H harm fun z hz =>
        (bound j z hz).1.trans ((eq hz).symm.trans_le (major z hz)))
    rw [zero, circleAverage_congr_sphere (show EqOn w (g j) (sphere 0 |r|) by
      rw [abs_of_pos hr]; exact eq)] at test
    exact test
  refine ge_of_tendsto (x := atTop) (f := fun j => circleAverage (g j) 0 r) ?_
    (Eventually.of_forall lower)
  simp only [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul]
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => ((cont j).comp (continuous_circleMap 0 r)).aestronglyMeasurable)
    (integrable_const C) (fun j => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => lim _ (edge t))
  rw [norm_eq_abs]
  exact (bound j _ (edge t)).2

end Kahler
