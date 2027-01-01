module

public import Kahler.CircleBall
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Kahler.HolomorphicNull
import Kahler.IntegrableBelow
import Kahler.LogCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Local integrability of the logarithm of a holomorphic function

Apply the one-variable submean inequality on complex lines through
a nonzero center. On a closed ball the regularizations have a common
integrable upper bound and a common integral lower bound. Fatou's lemma
then gives integrability even at zeros, by moving the center slightly.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
  {U : Set E} {h : E → ℂ} {x : E} {r : ℝ}

/-- Integrability and the ball submean inequality at a nonzero center.
The measure is not normalized. -/
theorem holomorphic_log_sq_closedBall (op : IsOpen U) (reg : DifferentiableOn ℂ h U)
    (sub : closedBall x r ⊆ U) (hx : h x ≠ 0)
    (nz : ∀ᵐ y ∂ν.restrict (closedBall x r), h y ≠ 0) :
    IntegrableOn (fun y => Real.log (‖h y‖ ^ 2)) (closedBall x r) ν ∧
      Real.log (‖h x‖ ^ 2) * ν.real (closedBall x r) ≤
        ∫ y in closedBall x r, Real.log (‖h y‖ ^ 2) ∂ν := by
  have := FiniteDimensional.proper ℂ E
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let u (n : ℕ) (y : E) := Real.log (‖h y‖ ^ 2 + ε n)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cont (n) : ContinuousOn (u n) (closedBall x r) :=
    (((reg.continuousOn.mono sub).norm.pow 2).add continuousOn_const).log
      fun y _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (he n)).ne'
  have int (n) := (cont n).integrableOn_compact (μ := ν) (isCompact_closedBall x r)
  refine integrable_and_integral_ge_of_tendsto_ae int (int 0) ?_ ?_ ?_
  · intro n
    refine ae_of_all _ fun y => Real.log_le_log
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (he n)) (add_le_add le_rfl ?_)
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    simp
  · intro n
    refine mul_measureReal_closedBall_le_integral_of_circleAverage ν (cont n) ?_
    intro y hy
    let line (t : ℂ) := x + t • (y - x)
    have d : Differentiable ℂ line := by unfold line; fun_prop
    have hd : AnalyticOnNhd ℂ (h ∘ line) (closedBall 0 1) := by
      have hol := reg.comp d.differentiableOn (Set.mapsTo_preimage line U)
      refine (hol.analyticOnNhd (op.preimage d.continuous)).mono ?_
      intro t ht
      exact sub (smul_sub_mem_closedBall hy (t := t) (by simpa using ht))
    have center : (h ∘ line) 0 = h x := by simp [line]
    have mean := log_sq_le_circleAverage hd (center.trans_ne hx) (he n)
    rw [center] at mean
    exact mean
  · filter_upwards [nz] with y hy
    have lim := (tendsto_const_nhds (x := ‖h y‖ ^ 2)).add small
    rw [add_zero] at lim
    exact lim.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))

/-- A nonzero center exists arbitrarily close to any point of an open
domain whose holomorphic zero set is null. -/
theorem holomorphic_log_sq_locallyIntegrableOn_of_ae (op : IsOpen U)
    (reg : DifferentiableOn ℂ h U) (nz : ∀ᵐ y ∂ν.restrict U, h y ≠ 0) :
    LocallyIntegrableOn (fun y => Real.log (‖h y‖ ^ 2)) U ν := by
  intro z hz
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz)
  have near := (ball_subset_ball (x := z) (half_lt_self hr).le).trans inside
  obtain ⟨x,hx,nonzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos ν z (half_pos hr)).ne' (ae_restrict_of_ae_restrict_of_subset near nz)
  have sub : closedBall x (r/2) ⊆ U :=
    (closedBall_subset_ball' (show r/2 + dist x z < r by linarith [mem_ball.mp hx])).trans inside
  have mem : z ∈ ball x (r/2) := by rwa [mem_ball, dist_comm, ← mem_ball]
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem mem),
    (holomorphic_log_sq_closedBall ν op reg sub nonzero
      (ae_restrict_of_ae_restrict_of_subset sub nz)).1⟩

end

theorem holomorphic_log_sq_locallyIntegrableOn {ι : Type*} [Fintype ι]
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {z p : ι → ℂ} {R : ℝ} {h : (ι → ℂ) → ℂ}
    (reg : ∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) (hp : p ∈ ball z R) (val : h p ≠ 0) :
    LocallyIntegrableOn (fun y => Real.log (‖h y‖ ^ 2)) (ball z R) ν :=
  holomorphic_log_sq_locallyIntegrableOn_of_ae ν isOpen_ball
    (fun y hy => ((reg y hy).differentiableAt (by norm_num)).differentiableWithinAt)
    (holomorphic_ae_ne ν reg hp val)

end Kahler
