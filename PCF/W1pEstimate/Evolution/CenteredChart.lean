module

public import Kahler.ScalarShift
public import Kahler.TimeLift
public import PCF.W1pEstimate.Evolution.Normalization
public import PCF.W1pEstimate.Evolution.DensityPotential

/-! # One velocity in the two normal frames

At a fixed time the spatially constant speed c can be arbitrary.
The potential tests use a fixed base point o, while the density test
only sees spatial derivatives and can retain the original pressure.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t m c : ℝ} {φ : ℝ → X → ℝ} {F P : X → ℝ}

/-- The normal background frame uses the increment of the centered potential.
The Poisson equation is supplied for the unshifted pressure. -/
def Potential.TimeChart.of_centered {n : ℕ} (s : NormalPair (Fin n) E)
    (π : E → X) (o : X)
    (flow : ∀ x, HasDerivAt (fun r => φ r x) (F x + P x + c) t)
    (hf : ∀ᶠ y in 𝓝 s.x, s.F y = (F (π y) : ℂ))
    (hs : ContDiffAt ℝ 3 (Function.uncurry (fun r y => φ r (π y) - φ r o)) (t,s.x))
    (hp : ContDiffAt ℝ 2 (fun y => (P (π y) : ℂ)) s.x)
    (poisson : s.lap (fun y => (P (π y) : ℂ)) = m - s.traceRicci) :
    TimeChart n E t m where
  s := s
  u := TimeLift.lift s.u (fun r y => φ r (π y) - φ r o) t 0
  P y := (P (π y) : ℂ) + ↑(-(P o + F o))
  at_u := TimeLift.value ..
  smooth := TimeLift.smooth (s.smooth.of_le (by norm_num)) hs _
  pressure := by
    have hc : ContDiffAt ℝ 2 (fun _ : E => (↑(-(P o + F o)) : ℂ)) s.x :=
      contDiffAt_const
    exact hp.add hc
  flow := by
    filter_upwards [hf] with y hy
    have d := TimeLift.velocity (x := y) (f := fun r y => φ r (π y) - φ r o)
      (d := F (π y) + centeredSource o P F (π y)) (c := 0) (t := t) s.u
      (by rw [add_zero]; exact centered_velocity o flow (π y))
    rw [hy]
    simpa only [centeredSource, sub_eq_add_neg, Complex.ofReal_add] using d
  poisson := by
    unfold NormalPair.lap at *
    rw [ScalarHessian.lap_add_const]
    exact poisson

/-- In the normal moving frame, subtract just the time-linear term
whose derivative is c at t. No derivative of c is required. -/
def Pressure.DensityChart.of_velocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : NormalPair ι E) (π : E → X)
    (flow : ∀ x, HasDerivAt (fun r => φ r x) (F x + P x + c) t)
    (hf : ∀ᶠ y in 𝓝 s.x, s.reverseLogDensity y = (F (π y) : ℂ))
    (hs : ContDiffAt ℝ 4 (Function.uncurry (fun r y => φ r (π y))) (t,s.x))
    (hr : ContDiffAt ℝ 3 (fun y => (F (π y) : ℂ)) s.x)
    (hp : ContDiffAt ℝ 3 (fun y => (P (π y) : ℂ)) s.x)
    (poisson : s.normalLap (fun y => (P (π y) : ℂ)) = m - (s.ricci s.g).trace.re) :
    DensityChart ι E t m where
  s := s
  u := TimeLift.lift s.b (fun r y => φ r (π y)) t c
  P y := (P (π y) : ℂ)
  at_u := TimeLift.value ..
  smooth := TimeLift.smooth s.baseSmooth hs _
  regular := hr.congr_of_eventuallyEq hf
  pressure := hp
  flow := by
    filter_upwards [hf] with y hy
    rw [hy, ← Complex.ofReal_add]
    exact TimeLift.velocity (f := fun r y => φ r (π y)) (c := c) s.b (flow (π y))
  poisson := poisson

end PCF.ContinuationEstimates
