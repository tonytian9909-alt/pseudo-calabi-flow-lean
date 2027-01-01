module

public import PCF.C0Estimate.CoverBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Waiting from uniform bounds on the potential, pressure and entropy -/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model.InCharts
open Kahler MeasureTheory Set

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)
  [CompactSpace M] [Nonempty M]

/-- On any shorter cylinder we get the same bound on elapsed time
times F. No initial pointwise density appears in the estimates. -/
theorem cylinder (tr : d.Trace) (ends : d.ThroughBoundary)
    {L U D B : ℝ} (hl : 0 < L) (hu : 0 ≤ U) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ I, m.Solution φ I → ∀ s T, s ≤ T → T - s ≤ L →
      Icc s T ⊆ I → Ioc s T ⊆ interior I →
      (∀ t ∈ Icc s T, ∀ x, |m.potential (φ t) x| ≤ U ∧ |m.P (φ t) x| ≤ D ∧
        |m.entropy (φ t)| ≤ B) → ∀ x, |(T - s) * m.F (φ T) x| ≤ C := by
  have hn : (0 : ℝ) < m.n := by exact_mod_cast m.dimPos
  obtain ⟨M₀,hm,ric⟩ := m.ricBound
  obtain ⟨A,K,ha,hk,est⟩ := PCF.Estimates.Waiting.extrema hn hl hm hd hb m.Rbar
  refine ⟨L*K + 2*A*U, by positivity, ?_⟩
  intro φ I sol s T hst len sub inside bd x
  have b (t : ℝ) (ht : t ∈ Icc s T) (y : M) :
      -(A*U) ≤ A * m.potential (φ t) y ∧ A * m.potential (φ t) y ≤ A*U := by
    rw [← abs_le, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (bd t ht y).1 ha.le
  have elapsed (t : ℝ) (ht : t ∈ Icc s T) : t-s ≤ L :=
    (sub_le_sub ht.2 (le_refl s)).trans len
  have atTime (t : ℝ) (ht : t ∈ Icc s T) (y : M) := est (t-s) (m.F (φ t) y)
    (m.P (φ t) y) (m.entropy (φ t)) (m.trace (φ t) y) (m.ric (φ t) y)
    (sub_nonneg.mpr ht.1) (elapsed t ht)
    (bd t ht y).2.1 (bd t ht y).2.2 (ric _ _) (m.traceLower _ _)
  have top := b T (right_mem_Icc.mpr hst) x
  apply abs_le.mpr
  constructor
  · obtain ⟨t,ht,y,limit,crit⟩ := a.parabolic_minimum (fun t => d.u (φ t))
      (f := barrier (m := m) φ s A) (dt := d.rate φ s A) hst
      (d.barrier_continuous ends sol sub A) (fun t _ => d.barrier_twice φ s A t)
      (d.barrier_deriv sol inside A)
    have z : -(L*K) ≤ (t-s) * m.F (φ t) y := by
      rcases crit with rfl | ⟨_,sign⟩
      · rw [sub_self, zero_mul]
        exact neg_nonpos.mpr (mul_nonneg hl.le hk)
      have f := (atTime t ht y).2 (by rw [← d.barrier_residual tr]; exact sub_nonpos.mpr sign)
      rw [← mul_neg]
      exact (mul_le_mul_of_nonpos_right (elapsed t ht)
        (neg_nonpos.mpr hk)).trans (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht.1))
    have endpt := limit T (right_mem_Icc.mpr hst) x
    unfold barrier at endpt
    linarith only [endpt, top.2, (b t ht y).1, z]
  · obtain ⟨t,ht,y,limit,crit⟩ := a.parabolic_maximum (fun t => d.u (φ t))
      (f := barrier (m := m) φ s (-A)) (dt := d.rate φ s (-A)) hst
      (d.barrier_continuous ends sol sub (-A)) (fun t _ => d.barrier_twice φ s (-A) t)
      (d.barrier_deriv sol inside (-A))
    have z : (t-s) * m.F (φ t) y ≤ L*K := by
      rcases crit with rfl | ⟨_,sign⟩
      · rw [sub_self, zero_mul]
        exact mul_nonneg hl.le hk
      have f := (atTime t ht y).1 (by rw [← d.barrier_residual tr]; exact sub_nonneg.mpr sign)
      exact (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht.1)).trans
        (mul_le_mul_of_nonneg_right (elapsed t ht) hk)
    have endpt := limit T (right_mem_Icc.mpr hst) x
    unfold barrier at endpt
    linarith only [endpt, top.2, (b t ht y).1, z]

end PCF.Flow.Model.InCharts
