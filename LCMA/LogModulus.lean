module

public import LCMA.WeakEstimates
public import LCMA.LogSummation
import Kahler.LogBands
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! # Logarithmic decay at the endpoint

Tian–Zheng, Corollary 1.8(iv), last passage from (5.42) to (1.11b).
The logarithm is log(e/d) for 0 < d ≤ 1. The full support of the
background probability turns the essential bound into the sup norm
of the same continuous representative used in the modulus estimate.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LogModulus

/-- The curve case has a different critical logarithmic power. -/
def exponent (n : ℕ) (m : ℝ) : ℝ :=
  if n = 1 then m - 1 else (m - (n : ℝ) + 1) / n

theorem exponent_pos {n : ℕ} {m : ℝ} (hn : 0 < n)
    (hm : (if n = 1 then 1 else (n : ℝ) - 1) < m) : 0 < exponent n m := by
  unfold exponent
  split_ifs at * with e
  · exact sub_pos.mpr hm
  · rw [show m - (n : ℝ) + 1 = m - ((n : ℝ) - 1) by ring]
    exact div_pos (sub_pos.mpr hm) (Nat.cast_pos.mpr hn)

variable {d α δ A : ℝ}

theorem decay (hδ : 0 < δ) (A : ℝ) :
    Tendsto (fun t : ℝ => A * Real.log (Real.exp 1 / t) ^ (-δ)) (𝓝[>] 0) (𝓝 0) := by
  have lim : Tendsto (fun t : ℝ => Real.exp 1 / t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (Real.exp_pos 1)
  simpa only [mul_zero,Function.comp_def] using
    ((tendsto_rpow_neg_atTop hδ).comp (Real.tendsto_log_atTop.comp lim)).const_mul A

/-- A single factor α^(-δ) suffices on the entire range of distances,
including the endpoint d = 1. -/
theorem rescale (ha : 0 < α) (ha₁ : α ≤ 1) (hδ : 0 ≤ δ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    Real.log (Real.exp 1 / d) ^ δ * Real.log (Real.exp 1 / d ^ α) ^ (-δ) ≤ α ^ (-δ) := by
  have pos := weight_pos hd hd₁
  have comp : α * Real.log (Real.exp 1 / d) ≤ Real.log (Real.exp 1 / d ^ α) := by
    rw [Real.log_div (Real.exp_pos _).ne' hd.ne',
      Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hd α).ne',
      Real.log_exp, Real.log_rpow hd, mul_sub, mul_one]
    exact sub_le_sub ha₁ le_rfl
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos ha pos) comp
    (neg_nonpos.mpr hδ)) (Real.rpow_nonneg pos.le δ)).trans_eq ?_
  rw [Real.mul_rpow ha.le pos.le, Real.rpow_neg pos.le, mul_left_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos pos δ).ne', mul_one]

variable {X : Type*} [MetricSpace X] (v : C(X, ℝ))

/-- The set in (1.11b). Its boundedness is part of the conclusion. -/
def values (δ : ℝ) : Set ℝ :=
  (fun d => Real.log (Real.exp 1 / d) ^ δ * continuousModulus v d) '' Ioc 0 1

theorem upper_iff :
    A ∈ upperBounds (values v δ) ↔
      ∀ d : ℝ, 0 < d → d ≤ 1 → Real.log (Real.exp 1 / d) ^ δ * continuousModulus v d ≤ A := by
  constructor
  · exact fun h d hd le => h ⟨d,⟨hd,le⟩,rfl⟩
  · rintro h _ ⟨d,⟨hd,le⟩,rfl⟩
    exact h d hd le

theorem sup_le (cap : A ∈ upperBounds (values v δ)) : sSup (values v δ) ≤ A :=
  csSup_le ⟨_,1,⟨one_pos,le_rfl⟩,rfl⟩ cap

end LogModulus

namespace SolutionEstimates
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s : ModulusConstants} {u f : X → ℝ} {h : ChartSolution ν g u f}
  (e : SolutionEstimates w ν s h) {A δ : ℝ}
include e

/-- Every scale in (5.42) is measured against one representative.
The two constants keep their separate dependence on the smoothing bound D. -/
theorem log_modulus (hδ : 0 < δ) (hA : 0 ≤ A)
    (cap : ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
      ENNReal.ofReal (A * Real.log (Real.exp 1 / t) ^ (-δ))) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ ‖v‖ ≤ (1 + s.D) * A ∧
      ∀ d : ℝ, 0 < d → d ≤ 1 → Real.log (Real.exp 1 / d) ^ δ * continuousModulus v d ≤
        (2 + s.D) * A * s.α ^ (-δ) := by
  obtain ⟨v,hv,mod⟩ := e.continuous_of_bound w ν (LogModulus.decay hδ A)
    (fun _ ht le => mul_nonneg hA (Real.rpow_nonneg (LogModulus.weight_pos ht le).le _)) cap
  refine ⟨v,hv,e.norm_le_at_one hv hA (by simpa using cap 1 one_pos le_rfl),?_⟩
  intro d hd le
  refine (mul_le_mul_of_nonneg_left (mod d hd le)
    (Real.rpow_nonneg (LogModulus.weight_pos hd le).le δ)).trans ?_
  rw [← mul_assoc (2 + s.D),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (LogModulus.rescale s.pos s.lt.le hδ.le hd le)
    (mul_nonneg (add_nonneg zero_le_two s.smoothing_nn) hA)

/-- (1.11b) with the exponent of Corollary 1.8(iv), given (5.42).
The endpoint m = 1 on curves has no positive power in this formula. -/
theorem log_endpoint {m : ℝ} (hn : 0 < Fintype.card ι)
    (hm : (if Fintype.card ι = 1 then 1 else (Fintype.card ι : ℝ) - 1) < m) (hA : 0 ≤ A) :
    let δ := LogModulus.exponent (Fintype.card ι) m
    (∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤
      ENNReal.ofReal (A * Real.log (Real.exp 1 / t) ^ (-δ))) →
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ BddAbove (LogModulus.values v δ) ∧
      ‖v‖ + sSup (LogModulus.values v δ) ≤ (1 + s.D) * A + (2 + s.D) * A * s.α ^ (-δ) := by
  intro δ cap
  obtain ⟨v,hv,bd,mod⟩ := e.log_modulus (LogModulus.exponent_pos hn hm) hA cap
  have upper := (LogModulus.upper_iff v).mpr mod
  exact ⟨v,hv,⟨_,upper⟩,add_le_add bd (LogModulus.sup_le v upper)⟩

open LogModulus

/-- Combine Claims 5.21 and 5.22 with the weak solution estimates.
The two claims may use different band sequences at different times.
The coefficient is independent of these sequences and of t. -/
theorem log_endpoint_of_bands {m K Λ C : ℝ} (hn : 0 < Fintype.card ι)
    (hm : (if Fintype.card ι = 1 then 1 else (Fintype.card ι : ℝ) - 1) < m)
    (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) :
    let δ := exponent (Fintype.card ι) m
    let S := K ^ (Fintype.card ι : ℝ)⁻¹
    let A := coefficient δ Λ C S
    (∀ t : ℝ, 0 < t → t ≤ 1 → ∃ z : ℕ → ℝ≥0∞,
      sourceError w ν g f t ≤ ENNReal.ofReal Λ *
        (ENNReal.ofReal (t * Real.exp (radius t)) + ∑' j, z j) ∧
      ∀ j : ℕ, let b := (2 : ℝ)^j * radius t
        z j ≤ ENNReal.ofReal (C * (Real.exp (-b) + S * b ^ (-δ)))) →
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u ∧ BddAbove (values v δ) ∧
      ‖v‖ + sSup (values v δ) ≤ (1 + s.D) * A + (2 + s.D) * A * s.α ^ (-δ) := by
  intro δ S A bands
  have hδ := exponent_pos hn hm
  have hS : 0 ≤ S := Real.rpow_nonneg hK _
  apply e.log_endpoint hn hm (coefficient_nonneg hδ hΛ hC hS)
  intro t ht le
  obtain ⟨z,split,cap⟩ := bands t ht le
  exact of_bands ht le hδ hΛ hC hS split cap

/-- Remark 5.23, last implication. The integral over the logarithmic
tail tends to zero separately for each source. The same argument works
in any dimension once that tail estimate is available. -/
theorem continuous_of_log_tail
    (int : Integrable (fun x => |f x| * Real.log (Real.exp 1 + |f x|)) (b.probability ν))
    (cap : ∀ t : ℝ, 0 < t → t ≤ 1 → sourceError w ν g f t ≤ ENNReal.ofReal (A *
      (Real.sqrt t + ∫ x in {x | radius t < Real.log (Real.exp 1 + |f x|)},
        |f x| * Real.log (Real.exp 1 + |f x|) ∂b.probability ν))) :
    ∃ v : C(X, ℝ), ⇑v =ᵐ[b.probability ν] u := by
  have large : Tendsto radius (𝓝[>] 0) atTop := by
    unfold radius
    simp only [one_div]
    exact tendsto_atTop_add_const_left _ 1
      ((Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_div_const zero_lt_two)
  have tail := (LogBands.tail_tendsto (h.source_measurable w ν) int).comp large
  have rt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have fin := (ENNReal.continuous_ofReal.tendsto _).comp ((rt.add tail).const_mul A)
  rw [add_zero,mul_zero,ENNReal.ofReal_zero] at fin
  apply e.criterion.2.1.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds fin
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht small
  exact cap t ht small.le

end SolutionEstimates
end LCMA
