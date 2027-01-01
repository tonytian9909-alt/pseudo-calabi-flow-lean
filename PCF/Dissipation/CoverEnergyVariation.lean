module

public import PCF.C0Estimate.CoverMoment
public import PCF.Equation.Poisson.CoverPressure
public import PCF.C0Estimate.Envelope
public import Kahler.Energy.CoverAubin
import Mathlib.Tactic.Ring

/-! # First variations against the same moving probability measure

Only the gap uses the pressure normalization. Its derivative and the
entropy derivative require no time regularity of the pressure.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.Model
open Kahler Set MeasureTheory

variable {H M κ : Type*} [MetricSpace M] {m : Model H M}
  {a : ComplexCover (Fin m.n) κ M} (d : m.InCharts a)

def flowSpeed (m : Model H M) (h : H) (x : M) :=
  PCF.velocity (m.F h x) (m.P h x) (m.entropy h)

namespace InCharts

include d in
theorem smoothSpeed (h : H) : a.Twice (m.flowSpeed h) := fun i =>
  ((d.smoothF h i).add ((d.pressure h i).of_le (by norm_num))).sub contDiffOn_const

theorem lapSpeed (h : H) : (d.u h).laplacian (m.flowSpeed h) = m.lapV d.lapF h := by
  have hp : a.Twice (m.P h) := fun i => (d.pressure h i).of_le (by norm_num)
  unfold flowSpeed PCF.velocity
  rw [(d.u h).laplacian_sub_const (m.entropy h) (fun x => m.F h x + m.P h x)]
  funext x
  simpa only [one_mul, d.poisson h _ (m.equation h), ← add_sub_assoc, lapV, lapF] using
    (d.u h).laplacian_linear (d.smoothF h) hp 1 1 x

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (Fin m.n → ℂ)) [haar : ν.IsAddHaarMeasure] (mean : d.Mean ν)

def diss (h : H) := (d.u h).dirichlet ν (m.flowSpeed h)

def grad (h : H) := (d.u h).dirichlet ν (m.potential h)

def mixed (h : H) := (d.u h).pairing ν (m.potential h) (m.flowSpeed h)

include mean

omit [Nonempty M] in
theorem moving_eq (h : H) (f : M → ℝ) :
    m.moving h f = ∫ x, f x ∂(d.u h).probability ν := by
  rw [moving, mean, ← d.density]
  exact (d.family.movingIntegral ν h f).symm

omit [Nonempty M] in
theorem gap_eq (h : H) :
    m.gap h = -(∫ x, m.potential h x ∂(d.u h).probability ν) := by
  rw [← d.moving_eq ν mean, moving, gap]
  simp only [mul_comm (m.potential h _)]

theorem aubin (normal : d.Normalized ν) (h : H) :
    m.mean (m.potential h) ≤ m.n * m.gap h ∧
    m.gap h ≤ m.n * m.mean (m.potential h) ∧
    d.grad ν h ≤ (m.n + 1 : ℝ) * m.gap h := by
  rw [mean, d.gap_eq ν mean]
  have hn : 0 < Fintype.card (Fin m.n) := by rw [Fintype.card_fin]; exact m.dimPos
  simpa only [Fintype.card_fin, normal h, sub_zero, zero_sub, grad] using
    (d.represents h).aubin_bounds a.cutoffs ν hn

theorem speed_zero (center : ∀ h, m.moving h (m.P h) = 0) (h : H) :
    (∫ x, m.flowSpeed h x ∂(d.u h).probability ν) = 0 := by
  have e : m.entropy h = ∫ x, m.F h x ∂(d.u h).probability ν :=
    d.moving_eq ν mean h (m.F h)
  have z := center h
  rw [d.moving_eq ν mean] at z
  have i {f} (hf : Continuous f) : Integrable (f : M → ℝ) ((d.u h).probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ii : Integrable (fun x => m.F h x + m.P h x) ((d.u h).probability ν) :=
    (i (d.contF h)).add (i (d.contP h))
  unfold flowSpeed PCF.velocity
  rw [integral_sub ii (integrable_const _),
    integral_add (i (d.contF h)) (i (d.contP h)), z, integral_const, probReal_univ, one_smul, e,
    add_zero, sub_self]

/-- Transport formula for a scalar observable. F is the log of the
volume ratio and its speed is Δ of the actual flow velocity. -/
theorem moving_variation (endpoints : d.ThroughBoundary) (f g : H → M → ℝ)
    (continuous : ∀ φ I, m.smooth φ I →
      ContinuousOn (Function.uncurry fun r => f (φ r)) (I ×ˢ univ))
    (regular : ∀ φ I, m.smooth φ I → ∀ i,
      ContDiffOn ℝ 1 (Function.uncurry fun r y => f (φ r) (a.e i y))
        (interior I ×ˢ (a.e i).source))
    (pointwise : ∀ φ I, m.Solution φ I → ∀ t ∈ interior I, ∀ x,
      HasDerivAt (fun r => f (φ r) x) (g (φ t) x) t) :
    Variation m (fun h => m.moving h (f h))
      (fun h => ∫ x, g h x + f h x * m.lapV d.lapF h x ∂(d.u h).probability ν) := by
  simp_rw [← d.moving_eq ν mean]
  refine d.integral_variation ν mean (fun h x => Real.exp (m.F h x) * f h x)
    (fun h x => Real.exp (m.F h x) * (g h x + f h x * m.lapV d.lapF h x)) ?_ ?_ ?_
  · exact fun φ I hs => (endpoints.density φ I hs).rexp.mul (continuous φ I hs)
  · exact fun φ I hs i => (d.jointF_one hs i).exp.mul (regular φ I hs i)
  intro φ I sol t ht x
  convert (d.density_deriv sol ht x).exp.mul (pointwise _ _ sol t ht x) using 1
  ring

theorem gap_variation (center : ∀ h, m.moving h (m.P h) = 0) (endpoints : d.ThroughBoundary) :
    Variation m m.gap (d.mixed ν) := by
  have v := d.moving_variation ν mean endpoints m.potential m.flowSpeed endpoints.potential
    (fun _ _ hs => d.jointPotential_one hs)
    (fun _ _ sol t ht x =>
      (sol.2 t (interior_subset ht) x).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
  intro φ I sol s t sub
  obtain ⟨c, dv⟩ := v φ I sol s t sub
  have e : m.gap = fun h => -m.moving h (m.potential h) :=
    funext fun h => by rw [d.gap_eq ν mean, d.moving_eq ν mean]
  rw [e]
  refine ⟨c.neg, fun r hr => ?_⟩
  have hd := (dv r hr).neg
  dsimp only at hd
  have i {f} (hf : Continuous f) : Integrable (f : M → ℝ) ((d.u (φ r)).probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ip : Continuous (fun x => m.potential (φ r) x * m.lapV d.lapF (φ r) x) :=
    (d.contPotential _).mul (d.contLapV _)
  rw [integral_add (i (a.continuous_test (d.smoothSpeed _))) (i ip),
    d.speed_zero ν mean center, zero_add, ← d.lapSpeed] at hd
  exact hd

theorem entropy_variation (endpoints : d.ThroughBoundary) :
    Variation m m.entropy (fun h => ∫ x, m.F h x * m.lapV d.lapF h x ∂(d.u h).probability ν) := by
  have v := d.moving_variation ν mean endpoints m.F (m.lapV d.lapF) endpoints.density
    (fun _ _ hs => d.jointF_one hs) (fun _ _ sol _ ht => d.density_deriv sol ht)
  intro φ I sol s t sub
  obtain ⟨c, dv⟩ := v φ I sol s t sub
  refine ⟨c, fun r hr => ?_⟩
  have hd := dv r hr
  dsimp only at hd
  have i {f} (hf : Continuous f) : Integrable (f : M → ℝ) ((d.u (φ r)).probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ip : Continuous (fun x => m.F (φ r) x * m.lapV d.lapF (φ r) x) :=
    (d.contF _).mul (d.contLapV _)
  rw [integral_add (i (d.contLapV _)) (i ip), ← d.lapSpeed,
    (d.u _).mean_lap a.cutoffs ν (d.smoothSpeed _), zero_add, d.lapSpeed] at hd
  exact hd

end InCharts
end PCF.Flow.Model
