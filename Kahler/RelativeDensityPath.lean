module

public import Kahler.RelativeDensity
public import Kahler.LinearizedTest
import Kahler.Parabolic.LogDetSecant

/-! # Joint log density of C² spatial perturbations

Only the complex Hessian of the perturbation is required to be
jointly continuous. The parameter space can include a boundary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus Set
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι κ M T : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [TopologicalSpace T]
  {a : ComplexCover ι κ M} (b : a.Potential) {I : Set T} {φ : T → M → ℝ}
  {i : κ}
local notation "W" => (ι → ℂ)

theorem continuousOn_metric_add_hessian
    (ch : ContinuousOn (fun z : T × W => a.hessian (φ z.1) i z.2)
      (I ×ˢ (a.e i).source)) :
    ContinuousOn (fun z : T × W => b.metric i z.2 + a.hessian (φ z.1) i z.2)
      (I ×ˢ (a.e i).source) :=
  (((Form.metric b).cont i).comp
    (continuousOn_snd (s := I ×ˢ (a.e i).source)) (fun _ h => h.2)).add ch

theorem continuousOn_relativeDensity_chart
    (reg : ∀ t ∈ I, a.Twice (φ t))
    (pos : ∀ t ∈ I, ∀ j y, y ∈ (a.e j).source →
      (b.metric j y + a.hessian (φ t) j y).PosDef)
    (ch : ContinuousOn (fun z : T × W => a.hessian (φ z.1) i z.2)
      (I ×ˢ (a.e i).source)) :
    ContinuousOn (fun z : T × W => b.relativeDensity (φ z.1) (a.e i z.2))
      (I ×ˢ (a.e i).source) := by
  have dg := (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn
    (b.continuousOn_metric_add_hessian ch)
  have db := (b.continuous_density i).comp
    (continuousOn_snd (s := I ×ˢ (a.e i).source)) (fun _ h => h.2)
  refine ((dg.log (fun z h => (Complex.pos_iff.mp (pos z.1 h.1 i z.2 h.2).det_pos).1.ne')).sub
    (db.log fun z h => (b.density_pos i z.2 h.2).ne')).congr fun z h => ?_
  rw [b.relativeDensity_eq (reg z.1 h.1) (pos z.1 h.1) h.2,
    log_det_re (pos z.1 h.1 i _ h.2), log_det_re (A := b.metric i z.2) (b.positive i _ h.2)]
  rfl

end Kahler.ComplexCover.Potential
