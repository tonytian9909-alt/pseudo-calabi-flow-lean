module

public import PCF.Flow.ConvergenceObservables
public import PCF.Properness.Minimizer
public import PCF.Dissipation.SpeedNatural

/-! # Smooth Mabuchi minimizers on a fixed complex cover

Start the normalized solution at the minimizing state and use its own
Dirichlet dissipation. There is no need to continue this short solution
or to compare it with a representative on an automorphism orbit.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]

namespace Analysis
variable (r : c.Analysis) {h : H}
include r

theorem diss_zero_of_minimum (min : ∀ k, c.model.mabuchi h ≤ c.model.mabuchi k) :
    c.charts.diss ν (haar := haar) h = 0 := by
  obtain ⟨T,ht,φ,init,sol⟩ :=
    (r.data.realization.localInputs r.theory.ready c.smooth_local).short h
  subst h
  exact ParabolicTheory.diss_zero_of_minimum
    (c.charts.dissipation ν (haar := haar) c.mean c.centered (r.data.endpoints r.theory)
      r.mabuchi_formula)
    (fun k => (c.family.u k).dirichlet_nonneg ν _)
    (c.charts.diss_zero_iff_speed ν (haar := haar) c.mean c.centered r.poincare)
    ht sol min

/-- This pointwise conclusion needs no choice of higher-order norms. -/
theorem traceRicci_of_minimum (min : ∀ k, c.model.mabuchi h ≤ c.model.mabuchi k) (x : X) :
    ((c.family.u h).frame (c.family.u h) x).traceRicci = c.model.Rbar :=
  (c.charts.scalar_intrinsic h x).symm.trans
    ((c.charts.diss_zero_iff_scalar ν (haar := haar) c.mean c.centered r.poincare h).mp
      (r.diss_zero_of_minimum min) x)

end Analysis

namespace HigherData
variable {r : c.Analysis} (d : HigherData r) {h : H}

theorem diss_zero_of_minimum (min : ∀ k, c.model.mabuchi h ≤ c.model.mabuchi k) :
    d.obs.diss h = 0 :=
  r.diss_zero_of_minimum min

theorem cscK_of_minimum (min : ∀ k, c.model.mabuchi h ≤ c.model.mabuchi k) :
    IsCscK c.model d.obs h :=
  (d.critical h).mp (d.diss_zero_of_minimum min)

end HigherData
end PCF.Flow.CoverModel
