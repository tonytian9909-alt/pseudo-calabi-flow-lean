module

public import Kahler.CompactIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Vanishing from an initial integral bound

Only positive times enter the differentiation. A scalar majorant tending
to zero at the initial time suffices, even without a continuous trace there.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A nonnegative continuous density whose total mass cannot increase
vanishes pointwise if its initial total mass is bounded above by zero. -/
theorem nonpos_of_initial (v D : ℝ → X → ℝ)
    (hc : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ))
    (dc : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ))
    (hd : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun r => v r x) (D t x) t)
    (en : ∀ t : ℝ, 0 < t → (∫ x, D t x ∂μ) ≤ 0)
    (nn : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ v t x)
    {b : ℝ → ℝ} (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (ini : ∀ t : ℝ, 0 < t → (∫ x, v t x ∂μ) ≤ b t)
    {t : ℝ} (ht : 0 < t) (x : X) : v t x ≤ 0 := by
  let mass (s : ℝ) := ∫ y, v s y ∂μ
  have der (s : ℝ) (hs : 0 < s) : HasDerivAt mass (∫ y, D s y ∂μ) s := by
    have h := TimeIntegral.integral_deriv (ν := μ) (g := D) (t := s) hc
    rw [isOpen_Ioi.interior_eq] at h
    exact h dc hd hs
  have anti : AntitoneOn mass (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => ∫ y, D s y ∂μ)
      (convex_Ioi _) (fun s hs => (der s hs).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun s hs => (der s (interior_subset hs)).hasDerivWithinAt
    · exact fun s hs => en s (interior_subset hs)
  have bound : mass t ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hb ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact (anti hs.1 ht hs.2.le).trans (ini s hs.1)
  have c := TimeIntegral.slice hc (show t ∈ Ioi 0 from ht)
  have eq : v t =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (nn t ht)
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (le_antisymm bound (integral_nonneg (nn t ht)))
  exact (congrFun ((c.ae_eq_iff_eq μ continuous_zero).mp eq) x).le

end Kahler
