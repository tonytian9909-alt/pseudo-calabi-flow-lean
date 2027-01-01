module

public import Kahler.LocalFormEnergy
import Kahler.ClosedAubinVariation
import Mathlib.Analysis.Calculus.MeanValue

/-! # Horizontal paths for the Mabuchi metric

The first variation of the normalized energy is the moving probability
mean of the velocity. Vanishing of that mean preserves the zero-energy
slice without an additional time-dependent shift.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory Set TimeIntegral

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler)
  {φ : ℝ → M → ℝ} (p : G.SmoothPath φ)
include h p

/-- The variation is stated on the original form for every real time. -/
theorem aubinEnergy_deriv (t : ℝ) :
    HasDerivAt (fun s => G.aubinEnergy (φ s)) (G.meanAt (φ t) (speed φ t)) t := by
  let ν := (volume : Measure (ι → ℂ))
  have path := h.smoothPath_iff.mpr p
  obtain ⟨u,rep⟩ := path.represents
  rw [← hasDerivWithinAt_univ,← h.meanAt_eq (p.smoothPotential t),(rep t).meanAt_eq ν]
  refine (h.potential.aubinMabuchi_derivWithin_of_joint ν convex_univ uniqueDiffOn_univ
    (fun s _ => rep s) (fun i => (path.charts i).of_le (by simp)) (mem_univ t)
    (fun x => ((p.velocity t).2 x).hasDerivWithinAt)).congr_of_mem ?_ (mem_univ t)
  intro s _
  exact (h.aubinEnergy_eq (p.smoothPotential s)).symm.trans ((rep s).aubinEnergy_eq ν)

theorem energySlice_of_horizontal (start : G.aubinEnergy (φ 0) = 0)
    (horizontal : ∀ t ∈ Icc (0:ℝ) 1, G.meanAt (φ t) (speed φ t) = 0) :
    ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ G.energySlice := by
  have eq := constant_of_has_deriv_right_zero (f := fun s => G.aubinEnergy (φ s))
    (a := 0) (b := 1) (fun s _ => (h.aubinEnergy_deriv p s).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [← horizontal s (mem_Icc_of_Ico hs)]
      exact (h.aubinEnergy_deriv p s).hasDerivWithinAt)
  exact fun t ht => ⟨p.smoothPotential t,(eq t ht).trans start⟩

end Kahler.ComplexCover.Form.LocallyKahler
