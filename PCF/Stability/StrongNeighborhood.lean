module

public import PCF.Equation.PressureShift
public import PCF.Equation.Poisson.CanonicalFlow
public import PCF.Continuation.LittleInitial
import PCF.Linearization.FiniteInterval
import Mathlib.Tactic.Positivity

/-! # A strong neighborhood before the first geometric restart

The initial point is only a strong coordinate. On a prescribed finite
interval the solution map controls every trajectory through the same
small ball. At a positive time we may enter the smooth zero-energy
slice after subtracting the constant initial energy.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The radius depends on the equilibrium, the time horizon and the
requested tolerance. Admissibility of the entire closed ball follows
from finite-time existence. -/
theorem equilibrium_control (x₀ : X) (heat : c.FrozenHeat) {l : E} (adm : l ∈ c.domain)
    (stat : (c.operator ν x₀ heat).velocity l = 0) {s η : ℝ} (hs : 0 < s) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : E, ‖z - l‖ ≤ ε → z ∈ c.domain ∧
      ∀ u : ℝ → E, u 0 = z → c.Evolves ν u (Ici 0) →
        ∀ t ∈ Icc 0 s, ‖u t - l‖ < η := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨r,hr,_,C,hC,start⟩ := (c.cauchy ν x₀ heat).finite adm stat hs
  have pos : 0 < C + 1 := by positivity
  refine ⟨min r (η / (C + 1)), lt_min hr (div_pos he pos), fun z hz => ?_⟩
  obtain ⟨v,init,sol,uniq,cap⟩ := start z (hz.trans (min_le_left _ _))
  refine ⟨init ▸ sol.adm (left_mem_Icc.mpr hs.le), fun u hu flow t ht => ?_⟩
  have strong := (c.evolves_iff ν x₀ heat _ _).mp flow
  rw [← uniq u hu (strong.restrict Icc_subset_Ici_self) ht]
  calc
    _ ≤ C * ‖z - l‖ := (le_add_of_nonneg_right (norm_nonneg _)).trans (cap t ht)
    _ ≤ C * (η / (C + 1)) := mul_le_mul_of_nonneg_left (hz.trans (min_le_right _ _)) hC
    _ < (C + 1) * (η / (C + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos he pos)
    _ = η := mul_div_cancel₀ _ pos.ne'

namespace ContinuationData
variable [CompleteSpace E] [CompleteSpace F] {c ν} (d : c.ContinuationData ν)

/-- An arbitrary global strong solution differs from its normalized
trajectory by one fixed constant, including at the initial time. -/
theorem normalized_evolution {u : ℝ → E} (sol : c.Evolves ν u (Ici 0)) :
    (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy (u 0)) ∧
      d.cover.NormalizedPath (d.cover.normalize ∘ u) := by
  have shift := (c.evolves_iff ν (Classical.arbitrary X) d.heat _ _).mp
    (sol.shift (d.cover.energy (u 0)))
  have zero := d.analysis.geometry.energy_normalize (sol.2.1 self_mem_Ici)
  have path := d.analysis.normalized_path shift zero
  have eq (t) (ht : t ∈ Ici 0) : d.cover.energy (u t) = d.cover.energy (u 0) :=
    (d.analysis.geometry.normalize_eq_iff (sol.2.1 ht)).mp (path.zero t ht)
  refine ⟨eq,d.analysis.normalized_path (shift.congr ?_) zero⟩
  intro t ht
  rw [Function.comp_apply, CoverModel.normalize, eq t ht]
  rfl

/-- Control the initial segment in the original gauge and obtain a
smooth normalized restart in the same neighborhood. The initial energy
shift is bounded separately so that it can be restored on the tail. -/
theorem equilibrium_restart (l : H) (stat : ∀ x, ParabolicTheory.speed d.cover.model l x = 0)
    {s η : ℝ} (hs : 0 < s) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : E, ‖z - c.coord l‖ ≤ ε →
      z ∈ c.domain ∧ ‖d.cover.energy z • c.unit‖ < η ∧
      ∀ u : ℝ → E, u 0 = z → c.Evolves ν u (Ici 0) →
        (∀ t ∈ Icc 0 s, ‖u t - c.coord l‖ < η) ∧
        (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy z) ∧
        d.cover.NormalizedPath (d.cover.normalize ∘ u) ∧
        ‖d.cover.normalize (u s) - c.coord l‖ < η := by
  have vel : (c.operator ν (Classical.arbitrary X) d.heat).velocity (c.coord l) = 0 := by
    apply d.analysis.data.realization.sep
    intro x
    exact (d.analysis.data.realization.velocity l x).trans ((stat x).trans (map_zero _).symm)
  obtain ⟨r,hr,early⟩ := c.equilibrium_control ν _ d.heat (c.mem_domain l) vel hs (half_pos he)
  have cont : ContinuousOn (fun z => d.cover.energy z • c.unit) c.domain :=
    d.cover.extension.choose_spec.1.smul continuousOn_const
  obtain ⟨δ,hδ,small⟩ := Metric.continuousOn_iff.mp cont _ (c.mem_domain l) _ (half_pos he)
  refine ⟨min r (δ / 2),lt_min hr (half_pos hδ),fun z hz => ?_⟩
  obtain ⟨adm,control⟩ := early z (hz.trans (min_le_left _ _))
  have near : dist z (c.coord l) < δ := by
    rw [dist_eq_norm]
    exact (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have shift := small z adm near
  have zero : d.cover.energy (c.coord l) = 0 := (d.cover.energy_eq l).trans (d.normalized l)
  rw [zero,zero_smul,dist_zero_right] at shift
  refine ⟨adm,shift.trans (half_lt_self he),fun u init sol => ?_⟩
  have bound := control u init sol
  obtain ⟨eq,path⟩ := d.normalized_evolution sol
  rw [init] at eq
  refine ⟨fun t ht => (bound t ht).trans (half_lt_self he),eq,path,?_⟩
  rw [CoverModel.normalize, eq s hs.le, sub_right_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (bound s (right_mem_Icc.mpr hs.le)) shift).trans_eq
    (add_halves η))

end ContinuationData
end PCF.Flow.CoverChart
