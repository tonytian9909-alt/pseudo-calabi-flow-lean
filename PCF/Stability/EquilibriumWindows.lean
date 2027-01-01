module

public import PCF.Stability.LimitRecovery
public import PCF.ShortTime.Existence
import Mathlib.Tactic.Linarith

/-! # From the equilibrium chart of §5 to the local windows in §7

The chart uses Banach coordinates. The geometric application must identify
normalized solutions in these coordinates, including the pressure gauge.
The chart's heat estimate and its two remainder estimates suffice for
the uniform local start and continuous-dependence conclusions.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set PCF.ParabolicTheory

variable {G H X E F : Type*} [Group G] [MulAction G H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Model H X} {q : Observables H X} {size : H → ℝ}
  {A : Operator E F} {base : E} {τ R : ℝ}

/-- A small ball of states is represented in the Banach space, and local
strong solutions can be read back in the model up to the indicated gauge. -/
structure Equilibrium (m : Model H X) (size : H → ℝ)
    (A : Operator E F) (base : E) (τ : ℝ) where
  coord : H → E
  distance : ∀ h, size h = ‖coord h - base‖
  stationary : A.velocity base = 0
  chart : A.Chart base (2*τ)
  identify : ∀ h u, u 0 = coord h → A.Solution u (Icc 0 (2*τ)) →
    MapsTo u (Icc 0 (2*τ)) (Metric.closedBall base chart.ρ) →
    ∃ ψ, ψ 0 = h ∧ m.Solution ψ (Ico 0 (2*τ)) ∧
      ∀ t ∈ Ico 0 (2*τ), coord (ψ t) = u t

/-- A finite horizon including time zero. No uniform choice as the
horizon tends to infinity is asserted. -/
def FiniteControl (m : Model H X) (size : H → ℝ) (τ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧
    ∀ ψ, m.Solution ψ (Ico 0 (2*τ)) → size (ψ 0) ≤ r →
      ∀ t ∈ Ico 0 (2*τ), size (ψ t) < R

namespace Equilibrium
variable (e : Equilibrium m size A base τ)
include e

theorem start (ht : 0 < τ) (hr : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ h, size h ≤ r →
      ∃ ψ, ψ 0 = h ∧ m.Solution ψ (Ico 0 (2*τ)) ∧
        ∀ t ∈ Ico 0 (2*τ), size (ψ t) < R := by
  have pos := div_pos (e.chart.radius_pos (half_pos hr))
    (mul_pos (by norm_num : (0:ℝ) < 4) e.chart.heat.pos)
  refine ⟨_, pos, fun h hh => ?_⟩
  rw [e.distance] at hh
  obtain ⟨u, init, sol, bound⟩ :=
    e.chart.equilibrium (by linarith) (half_pos hr) e.stationary hh
  have dom : MapsTo u (Icc 0 (2*τ)) (Metric.closedBall base e.chart.ρ) := by
    intro t ht'
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (bound t ht').trans (min_le_right _ _)
  obtain ⟨ψ, hψ, flow, same⟩ := e.identify h u init sol dom
  refine ⟨ψ, hψ, flow, fun t ht' => ?_⟩
  rw [e.distance, same t ht']
  exact ((bound t (Ico_subset_Icc_self ht')).trans (min_le_left _ _)).trans_lt (half_lt_self hr)

theorem control (ht : 0 < τ) (c : ContinuationEstimates.Cauchy m.criterionEquation) :
    FiniteControl m size τ := by
  intro R hr
  obtain ⟨r, pos, start⟩ := e.start ht hr
  refine ⟨r, pos, ?_⟩
  intro ψ sol small t ht'
  obtain ⟨u, hi, hu, bound⟩ := start _ small
  rw [c.overlap ψ u _ _ sol hu hi.symm ⟨ht', ht'⟩]
  exact bound t ht'

theorem windows [TopologicalSpace H] (ht : 0 < τ) (hr : 0 < R)
    (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (pull : ∀ g : G, ∀ ψ T, m.Solution ψ (Ico 0 T) →
      m.Solution (fun t => g • ψ t) (Ico 0 T))
    (decrease : EnergyDrop m)
    (h : SecondOrder m q {x | size x < R})
    (ascoli : ∀ U, U ⊆ regular m → UniformGeometry q U → ∃ L : Set H, IsCompact L ∧ U ⊆ L) :
    ∃ K : Set H, IsCompact K ∧ ∃ r : ℝ, Windows G m size K r R τ := by
  obtain ⟨K, compact, smooth⟩ := smooth_window h ht ascoli
  obtain ⟨r, pos, start⟩ := e.start ht hr
  refine ⟨K, compact, r, pos, ht, c, pull, ?_, ?_, smooth, decrease⟩
  · intro x small
    obtain ⟨u, hi, hu, _⟩ := start x small.le
    exact ⟨u, hi, hu⟩
  · intro ψ sol small t ht'
    obtain ⟨u, hi, hu, bound⟩ := start _ small.le
    rw [c.overlap ψ u _ _ sol hu hi.symm ⟨ht', ht'⟩]
    exact bound t ht'

end Equilibrium
end PCF.Flow.ParabolicTheory
