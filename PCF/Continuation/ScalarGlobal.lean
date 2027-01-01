module

public import PCF.Equation.PressureShift
public import PCF.Equation.Poisson.CanonicalFlow
public import PCF.Convergence.LittleConvergence

/-! # The same scalar initial value problem at short and long times

The normalized solution is shifted back by the initial energy. This
preserves the entire scalar evolution, including the pressure gauge.
The convergence statement reads the zero-energy representative only
at positive times.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory
open scoped ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def GlobalSolution (initial : E) (u : ℝ → E) : Prop :=
  u 0 = initial ∧ c.Evolves ν u (Ici 0) ∧
    (∀ v, v 0 = initial → c.Evolves ν v (Ici 0) → EqOn u v (Ici 0)) ∧
    ∀ i : κ, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) =>
      c.ev (a.e i z.2) (ι (u z.1))) (Ioi 0 ×ˢ (a.e i).source)

namespace ContinuationData
variable [CompleteSpace E] [CompleteSpace F] {c ν}
  (d : c.ContinuationData ν) (e : d.cover.Estimates)

theorem recover_initial {b : E} {v : ℝ → E}
    (init : v 0 = d.cover.normalize b) (path : d.cover.NormalizedPath v) :
    ∃ u, c.GlobalSolution ν b u ∧ (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy b) ∧
      EqOn (d.cover.normalize ∘ u) v (Ici 0) := by
  let k := d.cover.energy b
  let u := fun t => v t - (-k) • c.unit
  have start : u 0 = b := by
    change v 0 - (-k) • c.unit = b
    rw [init]
    change b - k • c.unit - (-k) • c.unit = b
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  have sol : c.Evolves ν u (Ici 0) :=
    ((c.evolves_iff ν (Classical.arbitrary X) d.heat v _).mpr path.strong).shift (-k)
  have strong := (c.evolves_iff ν (Classical.arbitrary X) d.heat u _).mp sol
  refine ⟨u,⟨start,sol,?_,d.analysis.strong_smooth strong⟩,?_,?_⟩
  · intro w hw sw
    exact d.analysis.theory.ready.unique_global strong ((c.evolves_iff ν (Classical.arbitrary X) d.heat w _).mp sw)
      (start.trans hw.symm)
  · intro t ht
    exact (d.analysis.geometry.energy_sub (path.strong.adm ht) (-k)).trans
      (by rw [path.zero t ht,zero_sub,neg_neg])
  · intro t ht
    refine (d.analysis.geometry.normalize_sub (path.strong.adm ht) (-k)).trans ?_
    rw [CoverModel.normalize, path.zero t ht,zero_smul,sub_zero]

include e in
theorem global (b : E) (adm : b ∈ c.domain) :
    ∃ u, c.GlobalSolution ν b u ∧ ∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy b := by
  obtain ⟨v,init,path,_⟩ := d.analysis.long_time_normalized e b adm
  obtain ⟨u,sol,energy,_⟩ := d.recover_initial init path
  exact ⟨u,sol,energy⟩


variable [PseudoMetricSpace H] {G W Z : Type*} [Group G] [MulAction G H]
  {base : H} (high : CoverModel.HigherData d.analysis)
  (act : d.cover.Action G base)
  (geo : letI := TopologicalSpace.induced c.coord inferInstance
    ∀ l, IsCscK d.cover.model high.obs l →
      Nonempty (LocalGeometry G W Z d.cover.model high.obs c.coord l))

include e act geo in
/-- Properness is used only for the last implication. All positive
waiting times use the same limit and the same exponential rate. -/
theorem convergence (b : E) (adm : b ∈ c.domain) :
    ∃ u, c.GlobalSolution ν b u ∧ (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy b) ∧
      (ProperModulo G base d.cover.model.mabuchi →
        ∃ y, IsCscK d.cover.model high.obs y ∧
          PositiveExponential high.errors (d.cover.state ∘ d.cover.normalize ∘ u) y) := by
  obtain ⟨v,init,path,_,limit⟩ := d.analysis.convergence_little e high act geo _
    (d.analysis.geometry.normalize_mem adm) (d.analysis.geometry.energy_normalize adm)
  obtain ⟨u,sol,energy,eq⟩ := d.recover_initial init path
  refine ⟨u,sol,energy,fun proper => ?_⟩
  obtain ⟨y,crit,rate⟩ := limit proper
  exact ⟨y,crit,rate.congr fun _ ht => congrArg d.cover.state
    (eq (Ioi_subset_Ici_self ht)).symm⟩

end ContinuationData
end PCF.Flow.CoverChart

