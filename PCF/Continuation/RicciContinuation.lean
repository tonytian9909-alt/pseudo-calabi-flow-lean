module

public import PCF.Flow.ConvergenceObservables
public import PCF.Dissipation.SpeedNatural
public import PCF.C0Estimate.CoverMomentEvolution
import Kahler.CoverJacobianBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Continuation of a flow under a curvature bound

Chen–Zheng, §6. The trace estimate and the time integration below do not
use a pressure modulus. The extension step uses the LCMA resolvent and the
Cheng–Tian criterion. This gives a second proof on the normalized cover
without using the weighted moment argument or a global solution.
-/

public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ComplexOrder

/-- A derivative bound on the open interval controls an increment between
closed endpoints. This includes the degenerate interval without any sign
condition on the bound. -/
theorem increment_le_of_interior_derivative {f g : ℝ → ℝ} {s t B : ℝ}
    (hst : s ≤ t) (cont : ContinuousOn f (Icc s t))
    (der : ∀ u ∈ Ioo s t, HasDerivAt f (g u) u)
    (bound : ∀ u ∈ Ioo s t, |g u| ≤ B) :
    |f t - f s| ≤ B * (t - s) := by
  rcases hst.eq_or_lt with rfl | lt
  · simp
  obtain ⟨u, hu, slope⟩ := exists_hasDerivAt_eq_slope f g lt cont der
  have est := bound u hu
  rw [slope, abs_div, abs_of_pos (sub_pos.mpr lt)] at est
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp est

namespace Model.InCharts

variable {H X κ : Type*} [MetricSpace X] {m : Model H X}
  {a : ComplexCover (Fin m.n) κ X} (d : m.InCharts a)

/-- Both inequalities are relative to the moving metric. The coefficient
is the same on every chart and is fixed before contraction. -/
@[expose] def RicciPinched (K : ℝ) (h : H) : Prop :=
  ∀ i y, y ∈ (a.e i).source →
    ((d.u h).chartRicci i y + (K : ℂ) • (d.u h).metric i y).PosSemidef ∧
    ((K : ℂ) • (d.u h).metric i y - (d.u h).chartRicci i y).PosSemidef

/-- A static trace inequality. In the complex Laplacian convention the
factor is the complex dimension. -/
theorem scalar_bound_of_ricci {h : H} {K : ℝ} (pinch : d.RicciPinched K h) (x : X) :
    |d.scalar h x| ≤ K * m.n := by
  have lower := (d.u h).traceRicci_lower (d.u h) (A := K)
    (fun i y hy => (pinch i y hy).1) x
  have upper := (d.u h).traceRicci_upper (d.u h) (A := K)
    (fun i y hy => (pinch i y hy).2) x
  rw [d.scalar_intrinsic]
  simpa only [ComplexCover.Potential.frame_T_self, Fintype.card_fin, neg_mul] using
    abs_le.mpr ⟨by rw [← neg_mul]; exact lower, upper⟩

theorem scalar_defect_of_ricci {h : H} {K : ℝ} (pinch : d.RicciPinched K h) (x : X) :
    |m.Rbar - d.scalar h x| ≤ |m.Rbar| + K * m.n :=
  (abs_sub _ _).trans (add_le_add le_rfl (d.scalar_bound_of_ricci pinch x))

/-- Only the scalar defect on the open segment enters. No time derivative
of the density at the initial endpoint is required. -/
theorem density_increment (ends : d.ThroughBoundary)
    {φ : ℝ → H} {I : Set ℝ} (sol : m.Solution φ I) {s t B : ℝ}
    (hst : s ≤ t) (sub : Icc s t ⊆ I) (x : X)
    (bound : ∀ u ∈ Ioo s t, |m.Rbar - d.scalar (φ u) x| ≤ B) :
    |m.F (φ t) x - m.F (φ s) x| ≤ B * (t - s) := by
  have cont : ContinuousOn (fun u => m.F (φ u) x) (Icc s t) :=
    (ends.density φ I sol.1).comp (f := fun u => (u,x))
      (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨sub hu, mem_univ _⟩)
  have der (u : ℝ) (hu : u ∈ Ioo s t) :
      HasDerivAt (fun z => m.F (φ z) x) (m.Rbar - d.scalar (φ u) x) u := by
    have int : Ioo s t ⊆ interior I :=
      interior_maximal (Ioo_subset_Icc_self.trans sub) isOpen_Ioo
    rw [← d.lapSpeed_scalar, d.lapSpeed]
    exact d.density_deriv sol (int hu) x
  exact increment_le_of_interior_derivative hst cont der bound

/-- The bound holds up to any finite open endpoint. All constants are
chosen before the solution, the observation time and the spatial point. -/
theorem density_of_scalar_defect (ends : d.ThroughBoundary)
    {T B K : ℝ} (hK : 0 ≤ K) {φ : ℝ → H} (sol : m.Solution φ (Ico 0 T))
    (initial : ∀ x, |m.F (φ 0) x| ≤ B)
    (defect : ∀ t ∈ Ioo 0 T, ∀ x, |m.Rbar - d.scalar (φ t) x| ≤ K) :
    ∀ t ∈ Ico 0 T, ∀ x, |m.F (φ t) x| ≤ B + K * T := by
  intro t ht x
  have inc := d.density_increment ends sol ht.1
    (fun _ hu => ⟨hu.1, hu.2.trans_lt ht.2⟩) x
    (fun u hu => defect u ⟨hu.1, hu.2.trans ht.2⟩ x)
  rw [sub_zero] at inc
  calc
    _ ≤ |m.F (φ t) x - m.F (φ 0) x| + |m.F (φ 0) x| := by
      simpa only [sub_add_cancel] using abs_add_le (m.F (φ t) x - m.F (φ 0) x) (m.F (φ 0) x)
    _ ≤ K * T + B :=
      add_le_add (inc.trans (mul_le_mul_of_nonneg_left ht.2.le hK)) (initial x)
    _ = _ := add_comm _ _

theorem density_of_ricci (ends : d.ThroughBoundary)
    {T B K : ℝ} (hK : 0 ≤ K) {φ : ℝ → H} (sol : m.Solution φ (Ico 0 T))
    (initial : ∀ x, |m.F (φ 0) x| ≤ B)
    (pinch : ∀ t ∈ Ioo 0 T, d.RicciPinched K (φ t)) :
    ∀ t ∈ Ico 0 T, ∀ x, |m.F (φ t) x| ≤ B + (|m.Rbar| + K * m.n) * T :=
  d.density_of_scalar_defect ends (by positivity) sol initial
    (fun t ht => d.scalar_defect_of_ricci (pinch t ht))

end Model.InCharts

namespace CoverModel.Analysis

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
  (r : c.Analysis) (est : LCMA.CoverEstimates c.model.toFamily c.slice)

include r est

/-- The LCMA route to continuation only needs the scalar defect.
No state at the continuation time is given. -/
theorem extend_of_scalar_defect {T K : ℝ} (ht : 0 < T) (hK : 0 ≤ K) {φ : ℝ → H}
    (sol : c.model.Solution φ (Ico 0 T))
    (defect : ∀ t ∈ Ioo 0 T, ∀ x, |c.model.Rbar - c.charts.scalar (φ t) x| ≤ K) :
    ExtendsPast c.model φ T := by
  obtain ⟨B, bound⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (c.charts.contF (φ 0)).continuousOn
  have initial (x : X) : |c.model.F (φ 0) x| ≤ max 0 B :=
    (Real.norm_eq_abs _).symm.le.trans ((bound x (mem_univ x)).trans (le_max_right _ _))
  have density :=
    c.charts.density_of_scalar_defect (r.data.endpoints r.theory) hK sol initial defect
  refine extends_of_density r.criterion.extend (HigherData.traceEstimate r est) ht sol
    ⟨max 0 B + K * T, by positivity, ?_⟩
  rintro _ ⟨t, hu, rfl⟩
  exact density t hu

/-- Chen–Zheng, Theorem 6.1, via the LCMA estimate. -/
theorem extend_of_ricci {T K : ℝ} (ht : 0 < T) (hK : 0 ≤ K) {φ : ℝ → H}
    (sol : c.model.Solution φ (Ico 0 T))
    (pinch : ∀ t ∈ Ioo 0 T, c.charts.RicciPinched K (φ t)) :
    ExtendsPast c.model φ T :=
  r.extend_of_scalar_defect est ht (K := |c.model.Rbar| + K * c.model.n) (by positivity) sol
    (fun t hu => c.charts.scalar_defect_of_ricci (pinch t hu))

/-- The tail form of Proposition 6.8. One bound works for all trajectories
with the same time horizon, initial density bound and Ricci pinching.
In particular `controlled` includes a common C²ᵅ bound and all spatial orders. -/
theorem ricci_window (d : HigherData r) {T B K s : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hs : 0 < s) (ht : s < T) :
    ∃ D W A R : ℝ, ∃ L : ℕ → ℝ, ∀ φ : ℝ → H, c.model.Solution φ (Ico 0 T) →
      (∀ x, |c.model.F (φ 0) x| ≤ B) →
      (∀ t ∈ Ioo 0 T, c.charts.RicciPinched K (φ t)) →
      ∀ t ∈ Ico s T, r.criterion.controlled d.obs D W A R L (φ t) := by
  have hT := hs.trans ht
  obtain ⟨_,_,_,_,_,_,smooth⟩ := r.criterion.window (HigherData.traceEstimate r est)
    d.higher (B + (|c.model.Rbar| + K * c.model.n) * T) (by positivity)
  obtain ⟨D,W,A,R,L,all⟩ := smooth T s hs ht
  refine ⟨D,W,A,R,L,fun φ sol initial pinch => ?_⟩
  have density := c.charts.density_of_ricci (r.data.endpoints r.theory) hK sol initial pinch
  simpa only [zero_add] using all φ _ sol 0 (by rw [zero_add])
    (fun t hu => density t (by simpa only [zero_add] using hu))

end CoverModel.Analysis
end PCF.Flow
