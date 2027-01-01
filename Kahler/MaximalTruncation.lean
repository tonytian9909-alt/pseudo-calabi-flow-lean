module

public import Kahler.CompactMaximal
public import KahlerExtension.Foundations.Plurisubharmonic.RealTruncate
import KahlerExtension.Foundations.Plurisubharmonic.UpperCompact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact comparison with possibly singular competitors

Use the extended-real PSH predicate from the extension library, whose
submean inequality integrates the deficit from a finite upper bound.
On bounded functions this agrees with the real circle test, without
continuity of the boundary trace. For a competitor dominated outside
a compact set, the only further bound needed is on that compact set.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set Metric MeasureTheory Filter KahlerExtension

/-- The Haar and angular means agree for bounded upper semicontinuous
boundary values. Rotating once in each variable avoids any continuity
requirement on the function being averaged. -/
theorem circleLaw_mean_of_usc {f : ℂ → ℝ} {C : ℝ}
    (usc : UpperSemicontinuousOn f (sphere 0 1)) (bd : ∀ z ∈ sphere 0 1, |f z| ≤ C) :
    Integrable (fun a : Circle => f a) circleLaw ∧
      (∫ a : Circle, f a ∂circleLaw) = Real.circleAverage f 0 1 := by
  have int {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      {μ : Measure Y} [IsFiniteMeasure μ] {g : Y → ℂ} (cg : Continuous g)
      (mem : ∀ y, g y ∈ sphere 0 1) : Integrable (fun y => f (g y)) μ := by
    have h := usc.comp cg.continuousOn (show MapsTo g univ (sphere 0 1) from fun y _ => mem y)
    rw [upperSemicontinuousOn_univ_iff] at h
    exact Integrable.of_bound h.measurable.aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact bd _ (mem y))
  refine ⟨int (g := fun a : Circle => a) continuous_subtypeVal (fun a => by simp), ?_⟩
  let F (θ : ℝ) (a : Circle) := f (circleMap 0 1 θ * (a : ℂ))
  have i : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod circleLaw) :=
    int (g := fun p : ℝ × Circle => circleMap 0 1 p.1 * (p.2 : ℂ)) (by fun_prop)
      (fun p => by simp [norm_circleMap_zero])
  have rot (θ : ℝ) : (∫ a : Circle, F θ a ∂circleLaw) = ∫ a : Circle, f a ∂circleLaw :=
    circleLaw_integral_mul (fun a : Circle => f a)
      ⟨circleMap 0 1 θ, by simp [Submonoid.unitSphere, norm_circleMap_zero]⟩
  have ang (a : Circle) : (∫ θ in Ioc 0 (2 * Real.pi), F θ a) =
      2 * Real.pi * Real.circleAverage f 0 1 := by
    obtain ⟨η, rfl⟩ := Circle.exp_surjective a
    rw [Real.circleAverage_eq_integral_add η, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae (ae_of_all _ fun θ => by simp [F, circleMap, add_mul, Complex.exp_add])
  have eq := integral_integral_swap i
  simp_rw [rot, ang] at eq
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    probReal_univ, smul_eq_mul, one_mul, sub_zero, max_eq_left Real.two_pi_pos.le] at eq
  exact mul_left_cancel₀ Real.two_pi_pos.ne' eq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : Set E} {u : E → ℝ} {C : ℝ}

private theorem deficit_iff_circleAverage (usc : UpperSemicontinuousOn u D)
    (bd : ∀ z ∈ D, |u z| ≤ C) {x v : E} (disc : ∀ a : ℂ, ‖a‖ ≤ 1 → x + a • v ∈ D)
    {M : ℝ} (cap : ∀ a : ℂ, ‖a‖ ≤ 1 → u (x + a • v) ≤ M) :
    ((∫⁻ a : Circle, deficit M (fun z => (u z : EReal)) (x + (a : ℂ) • v) ∂circleLaw) ≤
      deficit M (fun z => (u z : EReal)) x) ↔
      u x ≤ Real.circleAverage (fun z : ℂ => u (x + z • v)) 0 1 := by
  have mem : MapsTo (fun z : ℂ => x + z • v) (sphere 0 1) D :=
    fun z hz => disc z (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hz))
  obtain ⟨i, avg⟩ := circleLaw_mean_of_usc (f := fun z : ℂ => u (x + z • v))
    (usc.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn mem)
    (fun z hz => bd _ (mem hz))
  have center : u x ≤ M := by simpa using cap 0 (by simp)
  have lo (a : Circle) : 0 ≤ M - u (x + (a : ℂ) • v) := sub_nonneg.mpr (cap _ (by simp))
  have val (z : E) : deficit M (fun y => (u y : EReal)) z = ENNReal.ofReal (M - u z) :=
    EReal.real_coe_toENNReal _
  simp only [val]
  have sub : Integrable (fun a : Circle => M - u (x + (a : ℂ) • v)) circleLaw :=
    (integrable_const M).sub i
  rw [← ofReal_integral_eq_lintegral_ofReal sub
    (Eventually.of_forall lo), ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr center),
    integral_sub (integrable_const M) i, integral_const, probReal_univ, one_smul,
    sub_le_sub_iff_left, avg]

/-- For bounded functions the real submean and extended deficit
formulations agree on any subset, with no ambient measurability assumption. -/
theorem boundedPSH_domRestrict_iff_isPSHOn (bd : ∀ z ∈ D, |u z| ≤ C) :
    boundedPSH D (D.domRestrict u) ↔ IsPSHOn (fun z => (u z : EReal)) D := by
  rw [boundedPSH, psh_domRestrict_iff]
  constructor
  · rintro ⟨⟨usc, mean⟩, _⟩
    refine ⟨?_, fun _ _ => EReal.coe_lt_top _, ?_⟩
    · intro z hz b hb
      obtain ⟨a, ha, ab⟩ := EReal.exists_between_coe_real hb
      filter_upwards [usc z hz a (EReal.coe_lt_coe_iff.mp ha)] with y hy
      exact (EReal.coe_lt_coe_iff.mpr hy).trans ab
    intro x v disc M cap
    exact (deficit_iff_circleAverage usc bd disc (M := M)
      (fun z hz => EReal.coe_le_coe_iff.mp (cap z hz))).mpr
      (mean x v 1 one_pos fun z hz => disc z (mem_closedBall_zero_iff.mp hz))
  intro p
  have usc : UpperSemicontinuousOn u D := by
    intro z hz a ha
    filter_upwards [p.1 z hz a (EReal.coe_lt_coe_iff.mpr ha)] with y hy
    exact EReal.coe_lt_coe_iff.mp hy
  refine ⟨⟨usc, ?_⟩, C, fun z => bd _ z.property⟩
  intro x v r hr disc
  have mem (z : ℂ) (hz : ‖z‖ ≤ 1) : x + z • ((r : ℂ) • v) ∈ D := by
    rw [smul_smul, mul_comm]
    apply disc
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have cap (z : ℂ) (hz : ‖z‖ ≤ 1) : u (x + z • ((r : ℂ) • v)) ≤ C :=
    (abs_le.mp (bd _ (mem z hz))).2
  have avg := (deficit_iff_circleAverage usc bd mem cap).mp
    (p.2.2 x _ mem C fun z hz => EReal.coe_le_coe_iff.mpr (cap z hz))
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  simpa only [add_zero, smul_smul, mul_comm _ (r : ℂ)] using avg

/-- A lower truncation of a singular competitor is an admissible real
competitor once a finite upper bound has been obtained. -/
theorem boundedPSH_realTruncation {w : E → EReal} (p : IsPSHOn w D)
    (upper : ∀ z ∈ D, w z ≤ (C : EReal)) (a : ℝ) :
    boundedPSH D (D.domRestrict (realTruncation D w a)) := by
  obtain ⟨B, bound⟩ := p.realTruncation_bounded a upper
  exact (boundedPSH_domRestrict_iff_isPSHOn (C := B)
    (fun z _ => (Real.norm_eq_abs _).symm.trans_le (bound z))).mpr (p.realTruncation_psh a)

/-- A real lower bound for the reference function serves as a truncation
level. The reference function itself need not be plurisubharmonic. -/
theorem compact_realTruncation {f : D → ℝ} {w : E → EReal} {K : Set D} {a b : ℝ}
    (pw : IsPSHOn w D) (ck : IsCompact K) (bd : ∀ x, f x ∈ Icc a b)
    (out : ∀ x : D, x ∉ K → w (x : E) ≤ (f x : EReal)) :
    boundedPSH D (D.domRestrict (realTruncation D w a)) ∧
      (∀ x : D, w (x : E) ≤ (realTruncation D w a x : EReal)) ∧
      ∀ x : D, x ∉ K → realTruncation D w a x ≤ f x := by
  obtain ⟨B, _, ub⟩ := pw.compact_bound (ck.image continuous_subtypeVal)
    (show (Subtype.val : D → E) '' K ⊆ D by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have upper : ∀ z ∈ D, w z ≤ (↑(max b B) : EReal) := by
    intro z hz
    by_cases mem : (⟨z, hz⟩ : D) ∈ K
    · exact (ub z ⟨_, mem, rfl⟩).trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
    exact (out _ mem).trans (EReal.coe_le_coe_iff.mpr ((bd _).2.trans (le_max_left _ _)))
  refine ⟨boundedPSH_realTruncation pw upper a, ?_,
    fun y hy => pw.realTruncation_le y.property (out y hy) (bd y).1⟩
  intro x
  rw [pw.realTruncation_eq _ x.property]
  exact le_max_left _ _

/-- Compact comparison against arbitrary PSH functions, including poles. -/
def ExtendedMaximal (D : Set E) (u : D → ℝ) : Prop :=
  ∀ w : E → EReal, IsPSHOn w D → ∀ K : Set D, IsCompact K →
    (∀ x : D, x ∉ K → w (x : E) ≤ (u x : EReal)) → ∀ x : D, w (x : E) ≤ (u x : EReal)

/-- A singular competitor has a finite upper bound on the exceptional
compact set and is dominated elsewhere. Truncate at the lower bound of
the reference function. This preserves the exterior comparison and can
only increase the competitor. -/
theorem boundedPSH.compactMaximal_iff_extended {u : D → ℝ} (p : boundedPSH D u) :
    CompactMaximal (boundedPSH D) u ↔ ExtendedMaximal D u := by
  constructor
  · intro h w pw K ck out x
    obtain ⟨A, bd⟩ := p.2
    obtain ⟨q, inc, le⟩ := compact_realTruncation (f := u) (a := -A) (b := A)
      pw ck (fun y => abs_le.mp (bd y)) out
    exact (inc x).trans (EReal.coe_le_coe_iff.mpr (h _ q K ck le x))
  intro h w pw K ck out x
  obtain ⟨B, bd⟩ := pw.2
  have cap : ∀ z ∈ D, |extension D w z| ≤ B := by
    intro z hz
    rw [extension_of_mem hz]
    exact bd _
  have ext := (boundedPSH_domRestrict_iff_isPSHOn cap).mp (by rw [domRestrict_extension]; exact pw)
  have le := h _ ext K ck (fun y hy => EReal.coe_le_coe_iff.mpr
    ((extension_coe y).trans_le (out y hy))) x
  exact (extension_coe x).symm.trans_le (EReal.coe_le_coe_iff.mp le)

end Kahler.InverseCapacity
