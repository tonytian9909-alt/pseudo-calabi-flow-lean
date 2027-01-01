module

public import PCF.Dissipation.CoverEnergyVariation
public import PCF.Convergence.Limit
public import Kahler.CoverRicciChange
public import Kahler.CoverKernel
import Mathlib.Tactic.Ring

/-! # Vanishing dissipation and the Calabi energy on a compact cover

Green's formula and Poincaré identify the zero set of the Dirichlet
dissipation after fixing the moving mean of the pressure. The Calabi
test (6.32) uses no spectral gap or drift normalization. Only that test
requires two extra spatial derivatives of the scalar curvature.
-/
@[expose] public section
noncomputable section
open Kahler MeasureTheory Set

namespace PCF.Flow.Model.InCharts

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)

/-- The scalar in the convention Δ = tr ∂∂̄. -/
def scalar (h : H) (x : M) := m.ric h x - d.lapF h x

section Coordinates
open ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder

/-- This scalar is the trace of the moving Ricci form. Both background
terms cancel on differentiating the log-volume ratio in a fixed chart. -/
theorem scalar_chart (h : H) {i : κ} {y : Fin m.n → ℂ} (hy : y ∈ (a.e i).source) :
    d.scalar h (a.e i y) = (((d.u h).metric i y)⁻¹ * (d.u h).chartRicci i y).trace.re := by
  rw [scalar, d.ricci, lapF, ← d.density, ← d.b.traceRicci_change (d.u h) (d.u h),
    (d.u h).traceRicci_chart _ hy]

/-- Only the moving potential needs C⁶ for the scalar curvature test. -/
theorem twice_scalar_of_six (h : H)
    (hs : ∀ i, ContDiffOn ℝ 6 ((d.u h).v i) (a.e i).source) : a.Twice (d.scalar h) := by
  intro i y hy
  have hu : ContDiffAt ℝ 2 ((d.u h).metric i) y :=
    contDiff_gram X Y ((d.u h).smooth_at hy) (by norm_num)
  have hl : ContDiffAt ℝ 4 (logDet ((d.u h).metric i)) y :=
    (d.u h).smooth_logDet_of (by norm_num) hy (hs i)
  have hr : ContDiffAt ℝ 2 ((d.u h).chartRicci i) y :=
    (contDiff_gram X Y hl (m := 2) (by norm_num)).neg
  have inv := contDiff_inv hu (isUnit_iff_ne_zero.mpr ((d.u h).metric_det_pos hy).ne')
  have tr := (Matrix.traceLinearMap (Fin m.n) ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (inv.mul hr)
  refine ((Complex.reCLM.contDiff.contDiffAt.comp y tr).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  exact d.scalar_chart h hz

end Coordinates

theorem lapSpeed_scalar (h : H) (x : M) :
    (d.u h).laplacian (m.flowSpeed h) x = m.Rbar - d.scalar h x := by
  rw [d.lapSpeed, lapV, scalar]
  ring

theorem contScalar (h : H) : Continuous (d.scalar h) := by
  have eq : d.scalar h = fun x => m.Rbar - (d.u h).laplacian (m.flowSpeed h) x :=
    funext fun x => by rw [d.lapSpeed_scalar, sub_sub_cancel]
  rw [eq]
  exact continuous_const.sub ((d.u h).continuous_laplacian (d.smoothSpeed h))

theorem scalar_of_speed_zero (h : H) (hz : ∀ x, m.flowSpeed h x = 0) :
    ∀ x, d.scalar h x = m.Rbar := by
  intro x
  have e := (d.u h).laplacian_linear (d.smoothSpeed h) (d.smoothSpeed h) 0 0 x
  have z : (fun y => 0 * m.flowSpeed h y + 0 * m.flowSpeed h y) = m.flowSpeed h :=
    funext fun y => by simp [hz]
  rw [z, zero_mul, zero_add, d.lapSpeed_scalar] at e
  exact (sub_eq_zero.mp e).symm

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure]

def calabi (h : H) := ∫ x, (d.scalar h x - m.Rbar) ^ 2 ∂(d.u h).probability ν

def gradR (h : H) := (d.u h).dirichlet ν (d.scalar h)

theorem calabi_zero_iff (h : H) :
    d.calabi ν h = 0 ↔ ∀ x, d.scalar h x = m.Rbar := by
  unfold calabi
  rw [(d.u h).integral_sq_zero ν (f := fun x => d.scalar h x - m.Rbar)
    ((d.contScalar h).sub continuous_const)]
  simp only [sub_eq_zero]

omit [Nonempty M] in
theorem diss_zero_of_scalar (h : H) (hs : ∀ x, d.scalar h x = m.Rbar) :
    d.diss ν h = 0 := by
  rw [diss, ← (d.u h).pairing_self a.cutoffs ν (d.smoothSpeed h)]
  simp [ComplexCover.Potential.pairing, d.lapSpeed_scalar, hs]

section Stationary
variable (mean : d.Mean ν) (center : ∀ h, m.moving h (m.P h) = 0)
  (hp : UniformMovingPoincare (d.b.energyFamily a.cutoffs ν))
include mean center hp

theorem diss_zero_iff_speed (h : H) :
    d.diss ν h = 0 ↔ ∀ x, m.flowSpeed h x = 0 :=
  ⟨(d.represents h).zero_of_dirichlet ν hp (d.smoothSpeed h) (d.speed_zero ν mean center h),
    fun z => d.diss_zero_of_scalar ν h (d.scalar_of_speed_zero h z)⟩

theorem speed_zero_iff_scalar (h : H) :
    (∀ x, m.flowSpeed h x = 0) ↔ ∀ x, m.ric h x - d.lapF h x = m.Rbar :=
  ⟨d.scalar_of_speed_zero h, fun hs =>
    (d.diss_zero_iff_speed ν mean center hp h).mp (d.diss_zero_of_scalar ν h hs)⟩

theorem diss_zero_iff_scalar (h : H) :
    d.diss ν h = 0 ↔ ∀ x, m.ric h x - d.lapF h x = m.Rbar :=
  (d.diss_zero_iff_speed ν mean center hp h).trans (d.speed_zero_iff_scalar ν mean center hp h)

end Stationary

/-- The constant part of scalar curvature pairs to zero with Δv. -/
theorem calabi_eq_pairing (h : H) :
    d.calabi ν h = (d.u h).pairing ν (d.scalar h) (m.flowSpeed h) := by
  let L := (d.u h).laplacian (m.flowSpeed h)
  have c : Continuous L := (d.u h).continuous_laplacian (d.smoothSpeed h)
  have i {f : M → ℝ} (hf : Continuous f) : Integrable f ((d.u h).probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (fun x => (d.scalar h x - m.Rbar) ^ 2) =
      fun x => -(d.scalar h x * L x) + m.Rbar * L x := by
    funext x
    dsimp only [L]
    rw [d.lapSpeed_scalar]
    ring
  have i₁ : Continuous (fun x => -(d.scalar h x * L x)) := ((d.contScalar h).mul c).neg
  have i₂ : Continuous (fun x => m.Rbar * L x) := continuous_const.mul c
  rw [calabi, e, integral_add (i i₁) (i i₂), integral_neg, integral_const_mul]
  have hz : (∫ x, L x ∂(d.u h).probability ν) = 0 :=
    (d.u h).mean_lap a.cutoffs ν (d.smoothSpeed h)
  rw [hz, mul_zero, add_zero]
  rfl

/-- (6.32) in probability volume. Both gradient terms use the complex
Dirichlet convention, so there is no extra factor of two. -/
theorem calabi_sq_le (h : H) (hr : a.Twice (fun x => m.ric h x - d.lapF h x)) :
    d.calabi ν h ^ 2 ≤ d.gradR ν h * d.diss ν h := by
  rw [d.calabi_eq_pairing]
  exact (d.u h).pairing_sq_le a.cutoffs ν hr (d.smoothSpeed h)

/-- Only the non-curvature observables still need to be chosen. -/
def observables (gradF : H → ℝ) (size : ℕ → H → ℝ) (ellipticity : H → ℝ) :
    Observables H M where
  gradF := gradF
  size := size
  ellipticity := ellipticity
  diss := d.diss ν
  scalar := d.scalar
  calabi := d.calabi ν
  gradR := d.gradR ν

end PCF.Flow.Model.InCharts
