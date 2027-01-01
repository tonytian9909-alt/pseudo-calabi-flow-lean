module

public import PCF.Continuation.CoverAnalysis
public import PCF.Dissipation.CoverStationary
public import Kahler.LinearizedEnergy
public import Kahler.VolumeDerivative

/-! # The velocity and metric derivative inside a smooth solution

The local metric variation needs only the regularity in the definition
of a solution. The joint smoothness of the velocity follows separately
from interior smoothing of the potential.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Filter
open scoped ContDiff Topology Matrix.Norms.Operator

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {φ : ℝ → H} {t : ℝ} {i : κ} {y : Fin n → ℂ}

theorem metric_deriv {A : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν A)
    (sol : c.model.Solution φ (Ici 0)) (ht : 0 < t) (hy : y ∈ (a.e i).source) :
    HasDerivAt (fun s => (c.family.u (φ s)).metric i y)
      (a.hessian (c.model.flowSpeed (φ t)) i y) t := by
  have joint := c.joint φ _ sol.1 i
  rw [interior_Ici] at joint
  have reg := (PotentialChart.smooth_complexify joint).contDiffAt
    ((isOpen_Ioi.prod (a.e i).open_source).mem_nhds (show (t,y) ∈ _ from ⟨ht,hy⟩))
  apply ComplexHessian.hasDerivAt_gram ComplexCoordinates.X ComplexCoordinates.Y
    (u := fun s => (c.family.u (φ s)).localPotential i) (reg.of_le (by norm_num))
  filter_upwards [(a.e i).open_source.mem_nhds hy] with z hz
  have d := (sol.2 t ht.le (a.e i z)).hasDerivAt (Ici_mem_nhds ht)
  have e : (fun s => (c.family.u (φ s)).v i z) =
      fun s => c.model.potential (φ s) (a.e i z) + c.family.b.v i z :=
    funext fun s => sub_eq_iff_eq_add.mp (c.family.represents (φ s) i z hz)
  have h := d.add_const (c.family.b.v i z)
  rw [← e] at h
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

namespace Analysis
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} (r : c.Analysis)
include r

theorem global_velocity (sol : c.model.Solution φ (Ici 0)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.model.flowSpeed (φ z.1) (a.e i z.2))
      (Ioi 0 ×ˢ (a.e i).source) := by
  have op := (isOpen_Ioi (a := (0:ℝ))).prod (a.e i).open_source
  obtain ⟨df,sf⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen op).mp (r.global_smooth sol i)
  refine (sf.clm_apply (contDiffOn_const (c := (1,0)))).congr fun z hz => ?_
  have d := (df.differentiableAt (op.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  exact ((sol.2 z.1 (le_of_lt hz.1) (a.e i z.2)).hasDerivAt (Ici_mem_nhds hz.1)).unique d

theorem global_velocity_smooth (sol : c.model.Solution φ (Ici 0)) (ht : 0 < t) :
    a.SmoothScalar (c.model.flowSpeed (φ t)) := by
  intro i
  have g : ContDiffOn ℝ ∞ (fun y => (t,y)) (a.e i).source :=
    contDiffOn_const.prodMk contDiffOn_id
  have hi := (r.global_velocity sol i).comp g (fun _ hy => ⟨ht,hy⟩)
  simpa only [Function.comp_def] using hi

end Analysis
end PCF.Flow.CoverModel
