module

public import Kahler.CoordinateJet
import Kahler.CoverSegment
import Kahler.SmoothJet
import Mathlib.Tactic.NormNum

/-! # Bounded spatial Hessian and affine metric in local little Hölder norms -/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little ComplexHessian ComplexCoordinates
open scoped Matrix.Norms.Operator ContDiff

variable {I κ M E F : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a : ComplexCover I κ M} {ι : E →L[ℝ] F} {r : Realization M F}
  (c : Coordinates a ι r) {i : κ} {D : Set (I → ℂ)} [CompactSpace ↥D]
  (src : D ⊆ (a.e i).source)

include c src

theorem hessianField :
    ∃ T : E →L[ℝ] Space r.β ↥D (Matrix I I ℂ), ∀ u, ∀ z : D,
      Little.ev z (T u) = a.hessian (fun x => r.ev x (ι u)) i z := by
  obtain ⟨T,ct,eval⟩ := exists_continuous_family_on (K := D)
    (f := fun u => a.hessian (fun x => r.ev x (ι u)) i)
    (fun u _ hz => c.chartHessian u (src hz))
  have reg (u : E) (z : D) := (PotentialChart.smooth_complexify (c.regular u i)).contDiffAt
    ((a.e i).open_source.mem_nhds (src z.property))
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, cont := ct }, eval⟩
  · intro u v
    apply Little.sep
    intro z
    rw [map_add, eval, eval, eval]
    simpa only [hessian, map_add, Function.comp_def, one_mul, one_smul] using!
      gram_real_linear X Y 1 1 (reg u z) (reg v z)
  · intro k u
    apply Little.sep
    intro z
    rw [RingHom.id_apply, map_smul, eval, eval]
    simpa only [hessian, map_smul, Function.comp_def, smul_eq_mul, zero_mul, zero_smul,
      add_zero] using! gram_real_linear X Y k 0 (reg u z) (reg u z)

theorem metricField (b : a.Potential) :
    ∃ G : E → Space r.β ↥D (Matrix I I ℂ), ContDiff ℝ ∞ G ∧ ∀ u, ∀ z : D,
      Little.ev z (G u) = b.metric i z + a.hessian (fun x => r.ev x (ι u)) i z := by
  obtain ⟨T,eval⟩ := c.hessianField src
  have reg : ContDiffOn ℝ 1 (b.metric i) (a.e i).source := fun _ hz =>
    (contDiff_gram X Y (b.smooth_at hz) (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 4)).contDiffWithinAt
  let B := Jet.field r.pos r.lt (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥D))
    (a.e i).open_source src reg
  refine ⟨fun u => B + T u, contDiff_const.add T.contDiff, fun u z => ?_⟩
  rw [map_add, eval]
  rfl

end Kahler.ComplexCover.Coordinates
