module

public import PCF.Equation.Poisson.CanonicalTransport
public import PCF.Equation.Charts.CoordinateShift
public import Kahler.TransportedMetric

/-! # The canonical pressure equation under a chart translation

Only the background needs to be smooth. The potential varies in the
strong norm, and its inverse pullback is used only through pointwise
identities and continuity. The pointwise Laplacian and the gauge are
then handled by `CanonicalTransport`.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set Filter CoverModel.Stable
open scoped ContDiff Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  [CompleteSpace E] [CompleteSpace F]
  (x₀ : X) (sol : c.Solvable ν)
  (d : CoverModel H a ν ((c.poisson ν x₀ sol).evolution ι c.canonicalLog))
  (same : ∀ x, d.ev x = c.ev x)
  {i : κ} {y : Fin n → ℂ} (t : ChartTranslation (a.e i) y)

local notation "W" => Fin n → ℂ
local notation "A" => act d t
local notation "T" => target d t

include same

theorem translated_fields (sm : c.family.b.Smooth) :
    c.TransportFields ν x₀ sol d t := by
  let σ := fun z : W × E => t.σ z.1
  let w := fun z : W × E => (A z.1).symm z.2
  have reg : a.SmoothAction (fun z => σ z) :=
    (ComplexCover.smoothAction_translation t).reparam contDiff_fst
  have inv : a.SmoothAction (fun z => (σ z).symm) :=
    (ComplexCover.smoothAction_translation_inv t).reparam contDiff_fst
  have cont : Continuous (fun q : (W × E) × X => σ q.1 q.2) :=
    t.continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  have actEq (z : W × E) (x : X) : c.ev x (ι (w z)) = c.ev ((σ z).symm x) (ι z.2) := by
    have h := act_eval d t z.1 (w z) ((t.σ z.1).symm x)
    rw [Homeomorph.apply_symm_apply, same, same] at h
    exact h.symm.trans (congrArg (fun v => c.ev ((σ z).symm x) (ι v))
      ((A z.1).apply_symm_apply z.2))
  have read (z : W × E) (x : X) (f : F) : c.ev ((σ z).symm x) (T z.1 f) = c.ev x f := by
    rw [← same ((σ z).symm x), ← same x, target_eval]
    exact congrArg (fun x => d.ev x f) ((σ z).apply_symm_apply x)
  let f := fun z : W × E => T z.1 (c.canonicalLog (w z))
  let g := fun z : W × E => T z.1 (c.canonicalRicci (w z))
  have both (p : W × E) (hp : w p ∈ c.domain) :
      ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g p := by
    apply c.coordinates.transportedFields (σ := σ) (w := w) sm reg inv contDiffAt_snd actEq hp
      c.distance.chartBiLip cont
    filter_upwards [(inverseCont d t).continuousAt.eventually
      (c.open_domain.eventually_mem hp)] with z hz
    intro j u hu
    let s : Site a := ⟨j,u,hu⟩
    dsimp only [f,g]
    rw [read,read]
    have l := c.log_chart (u := w z) hz s
    have r := c.ricci_chart (u := w z) hz s
    rw [c.metric_split] at l r
    exact ⟨l,r⟩
  exact ⟨fun p hp => (both p hp).1.contDiffWithinAt, fun p hp => (both p hp).2.contDiffWithinAt⟩

end PCF.Flow.CoverChart

