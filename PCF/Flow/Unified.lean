module

public import PCF.Flow.ConvergenceObservables
public import PCF.Flow.FiniteTimeEstimates
public import PCF.Properness.CoverAction
public import PCF.Dissipation.SpeedTransport
public import PCF.Dissipation.DissNatural

/-! # One geometric route to both normalized pseudo-Calabi flow theorems

The origin and cocycle formulas for the Ricci primitive are static.
They determine the energy variation. There is no separate dissipative
flow law, pressure Hölder theorem, local stability theorem, or
continuation criterion among the arguments of these results.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]

namespace Analysis
variable (r : c.Analysis) (e : c.Estimates)

/-- Both estimates use a common comparison constant and the same
probability volume, chosen before any solution. -/
def assembled : CompactInputs c.model (c.family.b.probability ν) c.constant :=
  e.inputs r (c.energyInputs r.normalized (r.data.endpoints r.theory) r.mabuchi_formula)

include r e

/-- Theorem 6.5 on the given cover, without properness, a group
action, or higher order Schauder bounds. -/
theorem long_time (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ c.model.Solution φ (Ici 0) ∧
      ∀ ψ, ψ 0 = initial → c.model.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) :=
  (r.assembled e).long_time initial

/-- The same unique solution is jointly smooth in each spatial chart
for every positive time, before any quantitative tail estimates. -/
theorem long_time_smooth (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ c.model.Solution φ (Ici 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.family.φ (φ z.1) (a.e i z.2))
        (Ioi 0 ×ˢ (a.e i).source)) ∧
      ∀ ψ, ψ 0 = initial → c.model.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) := by
  obtain ⟨φ,init,sol,unique⟩ := r.long_time e initial
  exact ⟨φ,init,sol,r.global_smooth sol,unique⟩

/-- A finite-time solution enjoys the common bounds for all orders on
every interior tail and extends across its right endpoint. -/
theorem finite (d : HigherData r) {φ : ℝ → H} {T : ℝ}
    (ht : 0 < T) (sol : c.model.Solution φ (Ico 0 T)) :
    r.criterion.FiniteBounds d.obs φ T :=
  (r.assembled e).finite (q := d.obs) d.higher ht sol

variable [PseudoMetricSpace H] {G W Z : Type*} [Group G] [MulAction G H]
    {base : H} (d : HigherData r)
    (act : c.Action G base)
    (geo : letI := TopologicalSpace.induced c.coord inferInstance
      ∀ l, IsCscK c.model d.obs l →
        Nonempty (LocalGeometry G W Z c.model d.obs c.coord l))
include act geo

/-- One rate is chosen before both the order and the positive cutoff. -/
theorem convergence (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ c.model.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → c.model.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base c.model.mabuchi →
        ∃ y, IsCscK c.model d.obs y ∧ PositiveExponential d.errors φ y) :=
  let laws := act.laws r.normalized
  let change := act.change r.normalized c.size.lowerA c.size.upperA c.invariant
  let transport : ∀ h, ∀ g : G, ∀ x, ∃ y, speed c.model h x = speed c.model (g • h) y :=
    fun h g x => by
      obtain ⟨y,hy⟩ := (act.bij g).surjective x
      exact ⟨y, by
        change c.model.flowSpeed h x = c.model.flowSpeed (g • h) y
        rw [act.toPullback.velocity, Function.comp_apply, hy]⟩
  let inputs := r.assembled e
  let fixed := change.orbitDensity (inputs.geometry.of_volume _ inputs.mean)
  inputs.global_and_convergence_of_stability laws change
    (fun _ => rfl) rfl d.higher (d.strong (e.resolventEstimates r) fixed
      (act.toPullback.continuous_action r.normalized)
      ⟨laws.pull,act.toPullback.diss_eq,transport⟩ geo) initial

/-- Theorem 6.6 with smooth initial data. Only bounds on actual
solutions on the first unit interval are needed to include t = 0. -/
theorem exponential (initial : H)
    (early : ∀ ψ, ψ 0 = initial → c.model.Solution ψ (Ici 0) → ∀ y, IsCscK c.model d.obs y →
      ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 1, d.errors.total k (ψ t) y ≤ B) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ c.model.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → c.model.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base c.model.mabuchi →
        ∃ y, IsCscK c.model d.obs y ∧ Exponential d.errors φ y) := by
  obtain ⟨φ,init,sol,uniq,conv⟩ :=
    r.convergence e d act geo initial
  refine ⟨φ,init,sol,uniq,fun proper => ?_⟩
  obtain ⟨y,hy,rate⟩ := conv proper
  exact ⟨y, hy, rate.exponential (early _ init sol y hy)⟩

end Analysis
end PCF.Flow.CoverModel
