module

public import Kahler.ExponentialIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
import Kahler.ShrinkIntegral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Choose

/-! # Propagating local exponential integrability

A bound on one open set controls a value on any nonempty open
overlap. Following a chain of such overlaps transfers the estimate
from a neighborhood of a maximum to any other neighborhood. A single
finite cover handles both the starting and the final neighborhoods.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A lower bound somewhere in a prescribed subset of positive finite
mass. The exponent and integral bound determine the loss explicitly. -/
theorem exists_ge_of_exp_integral {U V : Set X} {u : X → ℝ} {ε C : ℝ}
    (sub : V ⊆ U) (mass : 0 < μ V) (finite : μ V ≠ ⊤)
    (he : 0 < ε) (hC : 0 < C) (hu : IntegrableOn (fun x => Real.exp (-ε * u x)) U μ)
    (cap : (∫ x in U, Real.exp (-ε * u x) ∂μ) ≤ C) :
    ∃ x ∈ V, -(Real.log (C / μ.real V) / ε) ≤ u x := by
  have pos : 0 < μ.real V := ENNReal.toReal_pos mass.ne' finite
  obtain ⟨x,hx,avg⟩ := exists_le_setAverage mass.ne' finite (hu.mono_set sub)
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at avg
  have bound := (setIntegral_mono_set hu (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall sub)).trans cap
  refine ⟨x,hx,?_⟩
  rw [neg_le, le_div_iff₀ he, Real.le_log_iff_exp_le (div_pos hC pos),
    neg_mul, mul_comm (u x), ← neg_mul]
  exact avg.trans (div_le_div_of_nonneg_right bound pos.le)

/-- The exponent and bound on an open set may depend on a lower
bound at a single point of that set. Neither the point nor the
function is chosen until after the two constants. -/
theorem AlphaInvariant.of_local [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {P : (X → ℝ) → Prop}
    (localBound : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ B : ℝ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
        ∀ u, P u → Continuous u → (∀ y, u y ≤ 0) → (∃ y ∈ U, -B ≤ u y) →
          (∫ z in U, Real.exp (-ε * u z) ∂μ) ≤ C) :
    AlphaInvariant (fun f => ∫ z, f z ∂μ) P := by
  classical
  choose U op mem est using localBound
  have conn : IsPreconnected (⋃ i, U i) := by
    rw [eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨x,mem x⟩)]
    exact isPreconnected_univ
  have int {u : X → ℝ} (cu : Continuous u) (ε : ℝ) :
      Integrable (fun x => Real.exp (-ε * u x)) μ :=
    (continuous_const.mul cu).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have transfer (i j : X) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ u, P u → Continuous u → (∀ y, u y ≤ 0) → (∃ y ∈ U i, 0 ≤ u y) →
        (∫ z in U j, Real.exp (-ε * u z) ∂μ) ≤ C := by
    have chain := (conn.transGen_of_iUnion op i j ⟨i,mem i⟩ ⟨j,mem j⟩).to_reflTransGen
    induction chain with
    | refl => simpa only [neg_zero] using est i 0
    | @tail j k _ overlap ih =>
      obtain ⟨ε,C,he,hC,prev⟩ := ih
      have mass := ((op j).inter (op k)).measure_pos μ overlap
      obtain ⟨δ,D,hd,hD,next⟩ := est k (Real.log (C / μ.real (U j ∩ U k)) / ε)
      refine ⟨δ,D,hd,hD,fun u pu cu top start => next u pu cu top ?_⟩
      obtain ⟨y,hy,low⟩ := exists_ge_of_exp_integral inter_subset_left mass
        (measure_ne_top _ _) he hC (int cu ε).integrableOn (prev u pu cu top start)
      exact ⟨y,hy.2,low⟩
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  have covers (x : X) : ∃ i : s, x ∈ U i.val := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  choose ε C he hC bound using fun ij : s × s => transfer ij.1 ij.2
  obtain ⟨δ,hd,small⟩ := (finite_range ε).isCompact.exists_forall_le' continuousOn_id
    (a := 0) (by rintro _ ⟨ij,rfl⟩; exact he ij)
  let D (i : s) := ∑ j : s, C (i,j)
  obtain ⟨L,upper⟩ := (finite_range D).bddAbove
  refine ⟨δ,max 1 L,hd,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro u pu cu mx
  obtain ⟨x,hx⟩ := mx.1
  obtain ⟨i,hi⟩ := covers x
  have top (y : X) : u y ≤ 0 := mx.2 (mem_range_self y)
  refine (integral_le_sum_restrict_of_cover (U := fun j : s => U j) covers
    (int cu δ) (fun _ => (Real.exp_pos _).le)).trans ?_
  refine le_trans ?_ ((upper (mem_range_self i)).trans (le_max_right _ _))
  refine Finset.sum_le_sum fun j _ => le_trans ?_
    (bound (i,j) u pu cu top ⟨x,hi,hx.ge⟩)
  apply integral_mono (int cu δ).integrableOn (int cu (ε (i,j))).integrableOn
  exact fun y => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (neg_le_neg (small _ (mem_range_self (i,j)))) (top y))

end Kahler
