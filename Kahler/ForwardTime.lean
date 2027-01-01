module

public import Kahler.ForwardTrace
public import Kahler.VolumeDerivative

/-! # Time derivative of the forward trace in a fixed chart -/

@[expose] public section
noncomputable section
namespace Kahler.NormalPair
open ComplexHessian MatrixCalculus Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E)

/-- The trace of the moving metric at one point of a time-dependent
potential in the same fixed chart. -/
def forwardAt (u : ℝ → E → ℂ) (r : ℝ) := (s.complexLap (u r) s.x).re

theorem forwardAt_eq {u : ℝ → E → ℂ} {t : ℝ} (hu : u t = s.u) :
    s.forwardAt u t = Wedge.trace s.a := by
  rw [forwardAt, hu]
  exact s.S_re

theorem d_forwardAt {u : ℝ → E → ℂ} {v : E → ℂ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) :
    HasDerivAt (s.forwardAt u) (s.normalLap v) t := by
  have h := trace_hasDerivAt (hasDerivAt_gram s.X s.Y hu hv)
  have ht := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  rw [s.normalLap_eq]
  unfold forwardAt complexLap traceBase
  simp only [s.inverseBase_eq, mul_one]
  exact ht

end Kahler.NormalPair
