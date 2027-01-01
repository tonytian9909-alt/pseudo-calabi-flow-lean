module

public import Kahler.Parabolic.FrozenMetric
public import Kahler.EvolvingGradient

/-! # Evaluating the log density and its gradient along a path -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (u b : a.Potential)

section Family
variable (p : ℝ → a.Potential) (x : M) (r : ℝ)

/-- For a family of potentials the evaluation identities hold separately
at every parameter. No time regularity of the frames is involved. -/
theorem frozen_evolvingLog :
    (u.frame b x).evolvingLog (fun t => u.frozen b (p t) x) r =ᶠ[𝓝 0]
      u.pull b (b.ratio (p r)) x :=
  u.frozen_log b (p r) x

theorem frozen_evolvingNorm :
    let s := u.frame b x
    let U := fun t => u.frozen b (p t) x
    let q := (p r).frame b x
    s.evolvingNorm U (s.evolvingLog U) r = (q.normSq q.reverseLogDensity 0).re :=
  u.frozen_norm_of_germ b (p r) (fun i => (b.smooth_ratio (p r) i).of_le (by norm_num)) x
    (u.frozen_evolvingLog b p x r) (b.reverse_germ (p r) x)

theorem frozen_evolvingTest (δ : ℝ) :
    let q := (p r).frame b x
    (u.frame b x).evolvingTest (fun t => u.frozen b (p t) x) δ r =
      Real.exp (δ * (b.ratio (p r) x)^2) * (q.normSq q.reverseLogDensity 0).re := by
  have e : (u.frame b x).evolvingLog (fun t => u.frozen b (p t) x) r (u.frame b x).x =
      (b.ratio (p r) x : ℂ) := u.frozen_log_center b (p r) x
  have en := u.frozen_evolvingNorm b p x r
  dsimp only at en ⊢
  rw [NormalPair.evolvingTest, en, e, Complex.ofReal_re]

end Family

end Kahler.ComplexCover.Potential
