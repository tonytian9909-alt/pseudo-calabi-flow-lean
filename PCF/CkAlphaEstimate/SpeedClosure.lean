module

public import PCF.Convergence.ReferenceChart

/-! # Extending the velocity estimate to limits in the short-time chart -/
@[expose] public section
namespace PCF.Flow.ParabolicTheory.Realization

variable {H X E F : Type*} [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Model H X} {A : PCF.ParabolicTheory.Operator E F} {q : Observables H X}
  (r : Realization m A) (th : A.Theory) (coord : Continuous r.coord)

include th coord

/-- Evaluation is continuous for each fixed point. The pressure and entropy
enter together through the normalized velocity. -/
theorem continuous_speed (x : X) : Continuous (fun h => speed m h x) := by
  have c := th.smooth.continuousOn.comp_continuous coord r.adm
  exact ((r.ev x).continuous.comp c).congr (fun h => r.velocity h x)

/-- A single constant persists on the closure even if high spatial norms
are only controlled on the original set. -/
theorem speed_closure {U : Set H} (cont : ContinuousOn q.diss (closure U))
    {C : ℝ} (bound : ∀ h ∈ U, ∀ x, |speed m h x| ^ 4 ≤ C * q.diss h) :
    ∀ h ∈ closure U, ∀ x, |speed m h x| ^ 4 ≤ C * q.diss h := by
  intro h hh x
  exact le_on_closure (fun y hy => bound y hy x)
    ((r.continuous_speed th coord x).abs.pow 4).continuousOn
    (continuousOn_const.mul cont) hh

end PCF.Flow.ParabolicTheory.Realization
