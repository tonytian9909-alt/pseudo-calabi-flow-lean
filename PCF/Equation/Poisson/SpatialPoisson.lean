module

public import PCF.Equation.Poisson.MeanLaplacian
public import Kahler.SpatialOrbit
import Kahler.TimeDerivatives

/-! # The volume-normalized Poisson inverse preserves spatially smooth paths

Conjugate the fixed inverse by translations, act on the entire compact
path at once, and read back the result at the centre of the translation.
No continuity of the translated pullbacks in operator norm is assumed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Function Set Filter CoverModel.Stable
open scoped ContDiff Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

local notation "R" => ContinuousLinearMap.comp (ContinuousLinearMap.inverse (c.meanLap ν)) ι
local notation "W" => Fin n → ℂ

variable [CompleteSpace E] [CompleteSpace F] (sol : c.Solvable ν) (sm : c.SmoothGeometry)
  {s : Set ℝ} [CompactSpace s]
include sol sm

theorem spatial_meanLap_inverse (u : ℝ → E) (ct : ContinuousOn u s)
    (reg : a.SpatiallySmoothOn (fun r x => c.ev x (ι (u r))) s) :
    a.SpatiallySmoothOn (fun r x => c.ev x (ι (R (u r)))) s := by
  intro i y hy
  let t := chartTranslation (a.e i) y hy
  let d := c.flowModel ν (a.e i y) sm sol
  let A := act d t
  let B := c.translatedMeanLap ν sol (a.e i y) sm t
  let P := fun z : W × E => (B z.1).inverse (ι z.2)
  have inv (b : W) : (B b).IsInvertible := c.translatedMeanLap_invertible ν sol _ sm t b
  have smooth : ContDiffOn ℝ ∞ P univ := by
    have dif : ContDiff ℝ ∞ B := c.smooth_translatedMeanLap ν sol _ sm t
    have h : ContDiffOn ℝ ∞ (fun z : W × E => (B z.1).inverse) univ := fun z _ =>
      (inv z.1).contDiffAt_map_inverse.comp_contDiffWithinAt (f := fun z : W × E => B z.1) z
        (dif.comp contDiff_fst).contDiffAt.contDiffWithinAt
    exact h.clm_apply (ι.contDiff.comp contDiff_snd).contDiffOn
  have eq (b : W) (v : E) : P (b,A b v) = A b (R v) := by
    apply (inv b).inverse_apply_eq.mpr
    change ι (A b v) = target d t b (c.meanLap ν ((A b).symm (A b ((c.meanLap ν).inverse (ι v)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,
      ← (c.meanLap_invertible ν sol).inverse_apply_eq.mp (rfl : (c.meanLap ν).inverse (ι v) = _)]
    exact compat d t b v
  let w (b : W) : C(↥s,E) := ⟨fun p => A b (u p),
    (A b).continuous.comp (continuousOn_iff_continuous_domRestrict.mp ct)⟩
  have orbit : SmoothPathAt (fun b r => A b (u r)) s 0 :=
    ⟨w,c.coordinates.smooth_path_orbit c.distance.chartBiLip reg t
      (v := w) (fun b p => act_eval d t b (u p)),Eventually.of_forall fun _ _ => rfl⟩
  have param : SmoothPathAt (fun b _ => b) s (0 : W) := by
    simpa only [iteratedDerivWithin_zero] using
      (SmoothPathAt.parameter_deriv (s := s) (a := (0 : W)) 0)
  obtain ⟨p,dp,val⟩ := (param.prodMk orbit).comp isOpen_univ smooth (fun _ _ => mem_univ _)
  let L := (d.strongEval (a.e i y)).compLeftContinuous ℝ ↥s
  refine ⟨L ∘ p,L.contDiff.contDiffAt.comp _ dp,?_⟩
  filter_upwards [val,t.local_eq] with b hb move r
  change d.ev _ (ι (p b r)) = _
  rw [hb,comp_apply,eq]
  exact (act_eval d t b _ _).trans (congrArg (fun x => d.ev x (ι (R (u r)))) move)

end PCF.Flow.CoverChart
