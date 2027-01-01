module

public import Kahler.Pluripotential.WeakLeviLimit
public import Kahler.Pluripotential.WeakLeviPSH
public import Kahler.MongeAmpere.MongeAmpereEnvelope

/-! # Continuous Kähler potentials and distributional positivity

The reverse implication uses only local convolution. For the forward
implication, any uniform approximation by classical PSH potentials
suffices. On a compact cover the centred equation provides one.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

/-- The current ω + i∂∂̄u is positive in the directional test formulation.
The reference volume for the tests is coordinate Lebesgue measure. -/
def WeakPSH (b : a.Potential) (u : M → ℝ) : Prop :=
  ∀ i, ContinuousWeakPSHOn MeasureTheory.volume (a.e i).source (b.v i + u ∘ a.e i)

theorem WeakPSH.psh (h : b.WeakPSH u) : b.ContinuousPSH u :=
  fun i => (h i).psh (a.e i).open_source

theorem ContinuousPSH.weak_of_twice (p : b.ContinuousPSH u) (d : a.Twice u) :
    b.WeakPSH u :=
  fun i => (p i).weak_of_classical MeasureTheory.volume (a.e i).open_source
    (((b.smooth i).of_le (by decide)).add (d i))

theorem WeakPSH.of_uniform {f : ℕ → M → ℝ} (p : ∀ n, b.WeakPSH (f n))
    (lim : TendstoUniformly f u atTop) : b.WeakPSH u := by
  intro i
  apply ContinuousWeakPSHOn.of_locally_uniform (fun n => p n i)
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp lim ε he] with n hn x _
  simpa only [Pi.add_apply, Function.comp_apply, dist_add_left] using hn (a.e i x)

theorem WeakPSH.of_classical_limit {f : ℕ → M → ℝ} (p : ∀ n, b.ContinuousPSH (f n))
    (d : ∀ n, a.Twice (f n)) (lim : TendstoUniformly f u atTop) : b.WeakPSH u :=
  WeakPSH.of_uniform (fun n => (p n).weak_of_twice (d n)) lim

end Kahler.ComplexCover.Potential

namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

theorem AffineMA.weakPSH (solve : b.AffineMA) (p : b.ContinuousPSH u) : b.WeakPSH u := by
  obtain ⟨_,_,_,rep,lim⟩ := solve.approximate_psh p
  exact WeakPSH.of_classical_limit (fun n => (rep n).continuousPSH) (fun n => (rep n).twice) lim

theorem AffineMA.weakPSH_iff (solve : b.AffineMA) :
    b.WeakPSH u ↔ b.ContinuousPSH u := ⟨WeakPSH.psh, solve.weakPSH⟩

end Kahler.ComplexCover.Potential
