module

public import PCF.Stability.SpectralStability
public import PCF.Dissipation.CoverSpectrum
public import PCF.Stability.StrongNeighborhood
public import PCF.Continuation.ScalarGlobal

/-! # Stability from the analytic inputs of global existence

A positive restart transfers the small-data theorem to the geometric
trajectory. Work in the original strong norm through this first interval.
On the tail restore the initial energy by adding a single constant.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory PCF.ParabolicTheory.Stability

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}

namespace CoverModel.HigherData
variable {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis}
  (d : HigherData r) (e : c.Estimates)

include e in
/-- The first positive time and spectral damping constant are independent
of the requested neighbourhood and of the initial potential. -/
theorem fixed_stability
    {l : H} (hl : IsCscK c.model d.obs l) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ η : ℝ, 0 < η →
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, c.model.Solution ψ (Ici 0) → ‖c.coord (ψ 0) - c.coord l‖ ≤ ε →
        (∀ t, 0 ≤ t → ‖c.coord (ψ t) - c.coord l‖ < η) ∧
        Damped (d.obs.diss ∘ ψ) τ γ ∧
        ∃ y, IsCscK c.model d.obs y ∧ ‖c.coord y - c.coord l‖ < η ∧
          TailRate d.errors ψ y (2*τ) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  let : FirstCountableTopology H := TopologicalSpace.firstCountableTopology_induced _ _ c.coord
  obtain ⟨spec⟩ := d.localSpectra e l hl
  have tr := traceEstimate r (e.resolventEstimates r)
  exact spec.stability r.data.realization r.theory r.criterion.cauchy
    (from_density r.criterion tr d.higher) (d.speed_from_density tr)
    (d.stationary l hl) c.continuous_ev c.faithful (.induced c.coord)
    d.limits d.comparison hl ((d.critical l).mpr hl)

include e in
/-- The restart may be taken at any positive time. No smoothness of the
original initial value or rate estimate near time zero is assumed. -/
theorem from_tail {u : ℝ → E} (path : c.NormalizedPath u)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {y : H} (hy : IsCscK c.model d.obs y)
    (late : TailRate d.errors (fun j => c.state (u (j+s))) y t) :
    PositiveExponential d.errors (c.state ∘ u) y := by
  let inputs := r.assembled e
  let moments := inputs.envelopes.toMomentInputs (inputs.geometry.of_volume _ inputs.mean) inputs.energy
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have rate : TailRate d.errors (c.state ∘ u) y (s+t) := TailRate.unshift late
  exact rate.positive_of_restarts d.limits d.comparison
    (inputs.energy.toEstimates moments inputs.waiting) inputs.continuation
    (traceEstimate r (e.resolventEstimates r)) r.criterion d.higher path.restart hy (add_pos hs ht)

end CoverModel.HigherData

namespace CoverChart

/-- Add back the conserved energy to the zero-energy representative. -/
def restored (c : CoverChart H a ι) (h : H) (k : ℝ) : E := c.coord h + k • c.unit

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] [CompleteSpace E] [CompleteSpace F] in
theorem restored_value (c : CoverChart H a ι) (h : H) (k : ℝ) (x : X) :
    c.ev x (ι (c.restored h k)) = c.family.φ h x - -k := by
  simpa only [restored,neg_smul,sub_neg_eq_add,c.potential] using c.ev_sub (c.coord h) (-k) x

end CoverChart

namespace CoverChart.ContinuationData

variable {c : CoverChart H a ι} (d : c.ContinuationData ν) (e : d.cover.Estimates)
  (high : CoverModel.HigherData d.analysis)

include e in
/-- Stability for arbitrary small strong data. The two distances to the
limit differ only by the initial energy gauge. PositiveExponential measures
the normalized potential and its metric, at any positive cutoff. -/
theorem nearby
    {l : H} (hl : IsCscK d.cover.model high.obs l) {η : ℝ} (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : E, ‖z - c.coord l‖ ≤ ε →
      z ∈ c.domain ∧ ∃ u, c.GlobalSolution ν z u ∧
        (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy z) ∧
        (∀ t ∈ Ici 0, ‖u t - c.coord l‖ < η) ∧
        ∃ y, IsCscK d.cover.model high.obs y ∧ ‖c.coord y - c.coord l‖ < η ∧
          ‖c.restored y (d.cover.energy z) - c.coord l‖ < η ∧
          PositiveExponential high.errors (d.cover.state ∘ d.cover.normalize ∘ u) y := by
  obtain ⟨τ,ht,_,_,trap⟩ := high.fixed_stability e hl
  obtain ⟨ρ,hρ,control⟩ := trap _ (half_pos he)
  obtain ⟨ε,hε,start⟩ := d.equilibrium_restart l (high.stationary l hl) one_pos
    (lt_min hρ (half_pos he))
  refine ⟨ε,hε,fun z hz => ?_⟩
  obtain ⟨adm,shift,restart⟩ := start z hz
  obtain ⟨u,sol,_⟩ := d.global e z adm
  obtain ⟨early,energy,path,near⟩ := restart u sol.1 sol.2.1
  let v := d.cover.normalize ∘ u
  have rep (t : ℝ) (h : 0 < t) : c.coord (d.cover.state (v t)) = v t := path.represented t h
  have small : ‖c.coord (d.cover.state (v (0+1))) - c.coord l‖ ≤ ρ := by
    rw [zero_add,rep _ one_pos]
    exact (lt_min_iff.mp near).1.le
  obtain ⟨stay,_,y,hy,close,late⟩ := control _ (path.restart 1 one_pos) small
  have restore (w : E) (h : ‖w - c.coord l‖ < η/2) :
      ‖(w + d.cover.energy z • c.unit) - c.coord l‖ < η := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h (lt_min_iff.mp shift).2).trans_eq
      (add_halves η))
  refine ⟨adm,u,sol,energy,?_,y,hy,close.trans (half_lt_self he),restore _ close,
    high.from_tail e path one_pos (mul_pos zero_lt_two ht) hy late⟩
  intro t h
  rcases le_or_gt t 1 with first | after
  · exact (lt_min_iff.mp (early t ⟨h,first⟩)).2.trans (half_lt_self he)
  have bound := stay (t-1) (sub_nonneg.mpr after.le)
  rw [sub_add_cancel] at bound
  have pos := one_pos.trans after
  have eq : c.coord (d.cover.state (v t)) + d.cover.energy z • c.unit = u t := by
    rw [rep t pos]
    change u t - d.cover.energy (u t) • c.unit + d.cover.energy z • c.unit = u t
    rw [energy t h,sub_add_cancel]
  exact eq ▸ restore _ bound

end CoverChart.ContinuationData
end PCF.Flow
