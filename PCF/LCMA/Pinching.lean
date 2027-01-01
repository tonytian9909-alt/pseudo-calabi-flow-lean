module

public import PCF.LCMA.Metric
import Kahler.MetricPinching
import Kahler.FormComparison
import Mathlib.Tactic.Positivity

/-! # Both metric bounds and the Ricci bound in Tian–Zheng, Lemma 2.2

The exponent in the metric upper bound is exactly (n−1)(1−η) for the
same η as in the lower bound. The Ricci bound uses only the rough
estimate. A single C covers both conclusions for every implicit step.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler MatrixCalculus
open scoped ComplexOrder

private theorem upper_coefficient {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (c η B : ℝ) :
    Real.exp B / (c * t ^ (1 - η)) ^ (n - 1) =
      Real.exp B / c ^ (n - 1) * t ^ (-(((n : ℝ) - 1) * (1 - η))) := by
  rw [mul_pow, ← Real.rpow_mul_natCast ht.le, Nat.cast_sub hn, Nat.cast_one,
    mul_comm (1 - η), Real.rpow_neg ht.le, div_mul_eq_div_div, div_eq_mul_inv]

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Equation (2.9b). All constants precede the old metric, time scale
and choice of auxiliary solution. -/
theorem pinching (hn : 0 < Fintype.card ι)
    (osc : PotentialOscillation b) (B : ℝ) (hb : 0 ≤ B) :
    ∃ η c C : ℝ, 0 < η ∧ η < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ g : b.SameClass, ImplicitSolvableAt g → (∀ x, |b.ratio g.val x| ≤ B) → ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ v : a.Potential, v.Represents g.val (fun x => -t * b.ratio v x) →
          ∀ i y, y ∈ (a.e i).source →
            (v.metric i y - ((c * t ^ (1 - η) : ℝ) : ℂ) • b.metric i y).PosSemidef ∧
            (((C * t ^ (-(((Fintype.card ι : ℝ) - 1) * (1 - η))) : ℝ) : ℂ) •
              b.metric i y - v.metric i y).PosSemidef ∧
            (v.chartRicci i y + ((C / t : ℝ) : ℂ) • v.metric i y).PosSemidef := by
  obtain ⟨η,c,hη,hη₁,hc,lower⟩ := lowerMetric hn osc B hb
  obtain ⟨A,ha,oscill⟩ := osc B hb
  obtain ⟨R,hr,ric⟩ := rough_ricci b hn B A hb ha
  let D := Real.exp B / c ^ (Fintype.card ι - 1)
  refine ⟨η,c,max D R,hη,hη₁,hc,hr.trans_le (le_max_right _ _),?_⟩
  intro g solve hf t ht ht₁ v hv i y hy
  have low := lower g solve hf t ht ht₁ v hv
  refine ⟨low i y hy, ?_, ?_⟩
  · have cap := (abs_le.mp (hv.implicit_density ht hf (a.e i y))).2
    have high := b.metric_upper_of_lower v (by positivity) low hy (Real.exp_le_exp.mpr cap)
    rw [upper_coefficient hn ht] at high
    exact form_mono high (b.positive i y hy).posSemidef
      (mul_le_mul_of_nonneg_right (le_max_left D R) (Real.rpow_nonneg ht.le _))
  · obtain ⟨φ,hφ⟩ := g.property
    have diff := oscill g.val hf φ hφ
    have h := ric g.val v φ hφ (fun x z => (le_abs_self _).trans (diff x z))
      hf t ht ht₁ hv i y hy
    rw [add_comm, ← sub_neg_eq_add] at h ⊢
    exact form_mono h (v.positive i y hy).posSemidef
      (div_le_div_of_nonneg_right (le_max_right D R) ht.le)

end PCF.LCMA
