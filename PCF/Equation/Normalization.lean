module

public import PCF.C0Estimate.MomentDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Changing the velocity normalization on a half-open time window

Tian–Zheng, (6.2), pp. 74–75, and Cheng–Tian, (1.4). The additive
correction is reset at the start of each window. It has a right derivative
at the initial time and requires no information at the final time.
-/

@[expose] public section
noncomputable section
namespace PCF.Flow

open Set Filter
open scoped Topology

variable {H X : Type*} {m : Model H X} {φ : ℝ → H} {s t T B b : ℝ}

/-- If c is a primitive of the entropy, adding c to the potential gives
the velocity in Cheng–Tian (1.4). The spatial metric is unchanged. -/
theorem Model.Solution.shift_velocity {φ : ℝ → H} {I : Set ℝ} {c : ℝ → ℝ}
    (sol : m.Solution φ I)
    (hc : ∀ t ∈ I, HasDerivWithinAt c (m.entropy (φ t)) I t) (t : ℝ) (ht : t ∈ I) (x : X) :
    HasDerivWithinAt (fun s => m.potential (φ s) x + c s)
      (m.F (φ t) x + m.P (φ t) x) I t := by
  have d := (sol.2 t ht x).add (hc t ht)
  rw [PCF.velocity, sub_add_cancel] at d
  exact d

/-- The spatially constant correction from the E = 0 representative. -/
def Model.entropyPrimitive (m : Model H X) (φ : ℝ → H) (s t : ℝ) : ℝ :=
  ∫ r in s..t, m.entropy (φ r)

@[simp] theorem Model.entropyPrimitive_start :
    m.entropyPrimitive φ s s = 0 := by
  simp [Model.entropyPrimitive]

theorem Model.entropyPrimitive_deriv_Icc (hc : ContinuousOn (m.entropy ∘ φ) (Icc s T))
    (ht : t ∈ Icc s T) :
    HasDerivWithinAt (m.entropyPrimitive φ s) (m.entropy (φ t)) (Icc s T) t := by
  have := Fact.mk ht
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)

/-- Apply the fundamental theorem on a slightly longer closed subinterval.
In particular, continuity or integrability up to T is unnecessary. -/
theorem Model.entropyPrimitive_deriv
    (hc : ∀ u ∈ Ico s T, ContinuousOn (m.entropy ∘ φ) (Icc s u))
    (t : ℝ) (ht : t ∈ Ico s T) :
    HasDerivWithinAt (m.entropyPrimitive φ s) (m.entropy (φ t)) (Ico s T) t := by
  obtain ⟨u, htu, hu⟩ := exists_between ht.2
  have hd := Model.entropyPrimitive_deriv_Icc (hc u ⟨ht.1.trans htu.le, hu⟩) ⟨ht.1, htu.le⟩
  apply hd.mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iic u, Iic_mem_nhds htu, fun _ h => ⟨h.2.1, h.1⟩⟩

namespace MomentData

section
variable [TopologicalSpace X] (a : MomentData m b)
include a

/-- Equal masses and unit background volume give an entropy bound with
the same constant as the pointwise upper bound on F. -/
theorem entropy_le (one : m.mean (fun _ => 1) = 1) {h : H}
    (hF : ∀ x, |m.F h x| ≤ B) : m.entropy h ≤ B := by
  have hcmp := a.meanComparison (fun x => Real.exp (m.F h x) * m.F h x)
    (fun _ => 1) (fun x => Real.exp (m.F h x)) 1 0 B
    ((a.contF h).rexp.mul (a.contF h)) continuous_const (a.contF h).rexp (by
      intro x
      rw [one_mul, zero_mul, add_zero, mul_comm B]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hF x)).2 (Real.exp_pos _).le)
  rw [one_mul, zero_mul, add_zero, a.sameMass h, one, mul_one] at hcmp
  exact hcmp

theorem entropyPrimitive_bound (one : m.mean (fun _ => 1) = 1) (hst : s ≤ t)
    (hF : ∀ r ∈ Icc s t, ∀ x, |m.F (φ r) x| ≤ B) :
    0 ≤ m.entropyPrimitive φ s t ∧ m.entropyPrimitive φ s t ≤ B * (t - s) := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hst (fun _ => a.entropy_nonneg _), ?_⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hst]
  intro r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (a.entropy_nonneg _)]
  exact a.entropy_le one (hF r (Ioc_subset_Icc_self hr))

/-- A single scalar correction on [s,T) for both the finite continuation
argument and the translated unit windows in (6.31). Its bound is B on
each unit window, independently of the starting time. -/
theorem criterion_window (one : m.mean (fun _ => 1) = 1)
    (sol : m.Solution φ (Ico s T))
    (hc : ∀ u ∈ Ico s T, ContinuousOn (m.entropy ∘ φ) (Icc s u))
    (hB : 0 ≤ B) (hF : ∀ r ∈ Ico s T, ∀ x, |m.F (φ r) x| ≤ B) :
    ∃ c : ℝ → ℝ, c s = 0 ∧ ∀ t ∈ Ico s T,
      0 ≤ c t ∧ c t ≤ B * (T - s) ∧
      HasDerivWithinAt c (m.entropy (φ t)) (Ico s T) t ∧
      ∀ x, HasDerivWithinAt (fun r => m.potential (φ r) x + c r)
        (m.F (φ t) x + m.P (φ t) x) (Ico s T) t := by
  have hd := Model.entropyPrimitive_deriv hc
  refine ⟨m.entropyPrimitive φ s, Model.entropyPrimitive_start, ?_⟩
  intro t ht
  obtain ⟨hlo, hhi⟩ := a.entropyPrimitive_bound one ht.1 (φ := φ)
    (fun r hr => hF r ⟨hr.1, hr.2.trans_lt ht.2⟩)
  exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le s) hB),
    hd t ht, sol.shift_velocity hd t ht⟩

end

/-- Joint continuity of F on each compact time cylinder supplies exactly
the continuity needed to differentiate the entropy integral. -/
theorem entropy_continuousOn [MetricSpace X] [CompactSpace X] (a : MomentData m b)
    (one : m.mean (fun _ => 1) = 1)
    (hc : ContinuousOn (fun p : ℝ × X => m.F (φ p.1) p.2) (Icc s T ×ˢ univ)) :
    ContinuousOn (m.entropy ∘ φ) (Icc s T) := by
  let f := fun t x => Real.exp (m.F (φ t) x) * m.F (φ t) x
  have hf (t : ℝ) : Continuous (f t) := (a.contF _).rexp.mul (a.contF _)
  have hu := (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
    (hc.rexp.mul hc)
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  have aux (u : ℝ) (hu : u ∈ Icc s T) (v : ℝ) (hv : v ∈ Icc s T) (d : dist u v < δ) :
      m.entropy (φ u) - m.entropy (φ v) ≤ ε / 2 := by
    have cmp := a.meanComparison (f u) (f v) (fun _ => 1) 1 (-1) (ε / 2)
      (hf u) (hf v) continuous_const (by
        intro x
        have hd : dist (u, x) (v, x) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt d hδ
        have hd' : dist (f u x) (f v x) < ε / 2 :=
          huδ (u, x) ⟨hu, mem_univ _⟩ (v, x) ⟨hv, mem_univ _⟩ hd
        rw [Real.dist_eq] at hd'
        rw [one_mul, neg_one_mul, ← sub_eq_add_neg, mul_one]
        exact (le_abs_self _).trans hd'.le)
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg, one, mul_one] at cmp
    exact cmp
  refine ⟨δ, hδ, ?_⟩
  intro u hu v hv d
  rw [Real.dist_eq, abs_lt, Function.comp_apply, Function.comp_apply]
  constructor
  · linarith only [aux v hv u hu ((dist_comm v u).trans_lt d), hε]
  · exact (aux u hu v hv d).trans_lt (half_lt_self hε)

end MomentData
end PCF.Flow
