module

public import Kahler.InteriorLpReference
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-! # Extending interior moment estimates from balls

Only the inner domain is covered. Every ball uses the same outer
domain, so the sum of finitely many constants works for all tests
and all parameters, including when the parameter set is empty.
Rescaling Haar measure preserves this constant.
-/
@[expose] public section
namespace Kahler.Schauder
open MeasureTheory Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} {p : ℝ} {U V : Set E} {A : E → Hess E →L[ℝ] ℝ}

omit [MeasurableSpace E] in
theorem continuousAt_derivativePair {u : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 u x) :
    ContinuousAt (derivativePair u) x := by
  have d := h.fderiv_right (m := 1) (by norm_num)
  exact d.continuousAt.prodMk (d.fderiv_right (m := 0) (by norm_num)).continuousAt

theorem InteriorMomentAt.smul {C : ℝ} (h : InteriorMomentAt ν p U V A C) (c : ℝ≥0) :
    InteriorMomentAt (c • ν) p U V A C := by
  intro u hu
  simp only [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [← mul_add, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h u hu) c.coe_nonneg

theorem InteriorMoment.smul (h : InteriorMoment ν p U V A) (c : ℝ≥0) :
    InteriorMoment (c • ν) p U V A := by
  obtain ⟨C,hC,cap⟩ := h
  exact ⟨C,hC,cap.smul c⟩

/-- The same finite subcover works for an arbitrary family of operators.
No topology on the parameter set is needed. -/
theorem InteriorMomentAt.of_balls [BorelSpace E] [IsFiniteMeasureOnCompacts ν]
    {T : Type*} {I : Set T} {A : T → E → Hess E →L[ℝ] ℝ}
    (hp : 0 ≤ p) (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    (bound : ∀ x r, 0 < r → closedBall x r ⊆ V → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ I, InteriorMomentAt ν p (ball x r) V (A t) C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, InteriorMomentAt ν p U V (A t) C := by
  choose r pos inside using fun x : closure U =>
    nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (sub x.property))
  let B (x : closure U) := ball x.val (r x)
  obtain ⟨s,cover⟩ := hc.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (pos ⟨x,hx⟩)⟩)
  choose C nn cap using fun x => bound _ _ (pos x) (inside x)
  refine ⟨∑ x ∈ s, C x, Finset.sum_nonneg (fun x _ => nn x), fun t ht u hu => ?_⟩
  let f (x : E) := ‖derivativePair u x‖ ^ p
  have cont : ContinuousOn (derivativePair u) (closure V) :=
    fun x hx => (continuousAt_derivativePair (hu x hx)).continuousWithinAt
  have int : IntegrableOn f (closure V) ν :=
    (cont.norm.rpow_const (p := p) fun _ _ => .inr hp).integrableOn_compact compact
  have part (x) (_ : x ∈ s) : Integrable ((B x).indicator f) ν :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (int.mono_set (ball_subset_closedBall.trans ((inside x).trans subset_closure)))
  have nonneg (y) : 0 ≤ f y := Real.rpow_nonneg (norm_nonneg _) _
  have piece (y x) (_ : x ∈ s) : 0 ≤ (B x).indicator f y :=
    indicator_nonneg (fun _ _ => nonneg _) _
  rw [← integral_indicator ho.measurableSet, Finset.sum_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg fun _ _ => nonneg _))
    (integrable_finsetSum s part) ?_).trans ?_
  · refine ae_of_all _ (indicator_le' ?_ fun y _ => Finset.sum_nonneg (piece y))
    intro y hy
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (cover (subset_closure hy))
    exact (indicator_of_mem mem f).symm.trans_le (Finset.single_le_sum (piece y) hx)
  · rw [integral_finsetSum s part]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_indicator isOpen_ball.measurableSet]
    exact cap x t ht u hu

theorem InteriorMoment.of_balls [BorelSpace E] [IsFiniteMeasureOnCompacts ν]
    (hp : 0 ≤ p) (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    (bound : ∀ x r, 0 < r → closedBall x r ⊆ V → InteriorMoment ν p (ball x r) V A) :
    InteriorMoment ν p U V A := by
  obtain ⟨C,hC,cap⟩ := InteriorMomentAt.of_balls (ν := ν) (I := (univ : Set Unit))
    (A := fun _ => A) hp ho hc op compact sub (by
      intro x r hr inside
      obtain ⟨D,hD,est⟩ := bound x r hr inside
      exact ⟨D,hD,fun _ _ => est⟩)
  exact ⟨C,hC,cap () (mem_univ _)⟩

variable {d : ℕ}
local notation "R" => EuclideanSpace ℝ (Fin d)

theorem uniform_interior_of_balls {I : Set ℝ} {A : ℝ → R → Hess R →L[ℝ] ℝ}
    (hp : 0 ≤ p) (ν : Measure R) [ν.IsAddHaarMeasure] {U V : Set R}
    (ho : IsOpen U) (hc : IsCompact (closure U)) (op : IsOpen V)
    (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    (bound : ∀ x r, 0 < r → closedBall x r ⊆ V → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ I, InteriorMomentAt volume p (ball x r) V (A t) C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, InteriorMomentAt ν p U V (A t) C := by
  obtain ⟨C,hC,cap⟩ := InteriorMomentAt.of_balls hp ho hc op compact sub bound
  rw [Measure.isAddLeftInvariant_eq_smul ν volume]
  exact ⟨C,hC,fun t ht => (cap t ht).smul _⟩

theorem GilbargTrudinger.interior (ref : GilbargTrudinger d p) (hd : 0 < d) (hp : 1 < p)
    (ν : Measure R) [ν.IsAddHaarMeasure] {U V : Set R} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    {a : R → Fin d → Fin d → ℝ} (ha : InteriorMatrix V a) :
    InteriorMoment ν p U V (fun y => matrixOperator (a y)) := by
  rw [Measure.isAddLeftInvariant_eq_smul ν volume]
  exact (InteriorMoment.of_balls (zero_le_one.trans hp.le) ho hc op compact sub
    (ref hd hp V op compact a ha)).smul _

end Kahler.Schauder
