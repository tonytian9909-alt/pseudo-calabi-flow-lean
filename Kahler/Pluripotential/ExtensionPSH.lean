module

public import Kahler.DomainPSH
public import KahlerExtension.Foundations.Pseudoconvex.Basic
import KahlerExtension.Foundations.Plurisubharmonic.MeanFailure
import KahlerExtension.Envelope.CousinDivision
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # Harmonic comparison and the plurisubharmonic weights of the extension theorem

On each affine disc solve the Dirichlet problem with the given boundary data.
Comparison at the centre gives the submean inequality for normalized Haar measure.
The same argument transports the exhaustion of a pseudoconvex domain.
-/

public section
namespace Kahler
open InnerProductSpace Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {u : E → ℝ}

/-- A continuous weight defined by harmonic comparison satisfies the disc
inequality used by the Ohsawa–Takegoshi extension theorem. -/
theorem ContinuousPSHOn.toExtension (h : ContinuousPSHOn U u) (op : IsOpen U) :
    KahlerExtension.IsPSHOn (fun z => (u z : EReal)) U := by
  apply KahlerExtension.isPSHOn_of_disc_mean h.cont
  intro x v hd
  by_cases hv : v = 0
  · simp [hv]
  have disc : ∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U :=
    fun z hz => hd z (mem_closedBall_zero_iff.mp hz)
  let f (z : ℂ) := u (x + z • v)
  have boundary : ContinuousOn f (sphere 0 1) := by
    intro z hz
    have hu := h.cont.continuousAt (op.mem_nhds (disc z (sphere_subset_closedBall hz)))
    exact (hu.comp (f := fun a : ℂ => x + a • v) (by fun_prop)).continuousWithinAt
  obtain ⟨p, harm, cont, eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere boundary
  have mean : InnerProductSpace.HarmonicContOnCl p (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨harm, by rw [closure_ball _ one_ne_zero]; exact cont⟩
  have avg : Real.circleAverage p 0 1 = Real.circleAverage f 0 1 :=
    Real.circleAverage_congr_sphere (by rwa [abs_one])
  rw [KahlerExtension.circleLaw_integral_eq_circleAverage boundary, ← avg, mean.circleAverage_eq]
  simpa only [zero_smul, add_zero] using
    h.compare x v hv 1 one_pos disc p cont harm (fun _ hz => (eq hz).ge) 0 (mem_ball_self one_pos)

/-- The smooth exhaustion of a chart domain provides a continuous PSH exhaustion
with exactly the same compact sublevel sets. -/
theorem PSHDomain.toExtension (h : PSHDomain U) : KahlerExtension.IsPseudoconvex U := by
  obtain ⟨ρ, _, psh, compact⟩ := h.exhaustion
  exact ⟨h.isOpen, ρ, psh.cont, psh.toExtension h.isOpen, compact⟩

end Kahler
