module

public import Kahler.MongeAmpere.W3Estimate
public import Kahler.RechartLength
import Kahler.RechartHeat
import Kahler.AtlasSmooth

/-! # The normalized Chen–He data under a change of charts

The determinant equation fixes the right-hand side as the relative
log density. Both the real differential norm and the original volume
are unchanged, so the input bound is exactly the same on either cover.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff Manifold ComplexOrder

/-- The real norm of a scalar differential is intrinsic. -/
theorem Rechart.differentialNorm {ι κ X J : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] {a : ComplexCover ι κ X} (r : a.Rechart J)
    (b : a.Potential) {F : X → ℝ} (reg : a.Twice F) :
    (r.pull b).differentialNorm F = b.differentialNorm F := by
  funext x
  rw [(r.pull b).differentialNorm_eq (r.twice reg),r.length,b.differentialNorm_eq reg]

variable {n : ℕ} {κ X J : Type*} [Fintype κ] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] {a : ComplexCover (Fin n) κ X}

/-- Eliminate the unspecified density without changing any of the
normalizations or assuming smoothness of the background. -/
theorem Potential.chenHeData_iff_relativeDensity (b : a.Potential) {q K : ℝ} {φ : X → ℝ} :
    b.ChenHeData q K φ ↔ a.SmoothScalar φ ∧ b.admissible φ ∧
      (∫ x, φ x ∂b.riemannianVolume) = 0 ∧ a.SmoothScalar (b.relativeDensity φ) ∧
      (∫ x, Real.exp (b.relativeDensity φ x) ∂b.riemannianVolume) =
        b.riemannianVolume.real univ ∧
      sobolev b.riemannianVolume q (b.relativeDensity φ)
        (b.differentialNorm (b.relativeDensity φ)) ≤ K := by
  let := a.realAtlas
  have charts {f : X → ℝ} (reg : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞ f) :
      a.SmoothScalar f := fun i =>
    contMDiffOn_iff_contDiffOn.mp (reg.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  constructor
  · rintro ⟨sm,mean,F,reg,eq,mass,cap⟩
    have adm : b.admissible φ := b.admissible_iff.mpr
      ⟨fun i => (charts sm i).of_le (by simp),fun i y hy => (eq i y hy).1⟩
    obtain ⟨u,rep⟩ := adm
    have density : F = b.relativeDensity φ := by
      rw [rep.relativeDensity_eq_ratio]
      funext x
      have hy := a.point_mem x
      rw [← a.point_eq x]
      apply Real.exp_injective
      apply mul_right_cancel₀ (Complex.pos_iff.mp (b.metric_det_pos hy)).1.ne'
      exact (eq _ _ hy).2.symm.trans (rep.positive_density _ _ hy).2
    subst F
    exact ⟨charts sm,⟨u,rep⟩,mean,charts reg,mass,cap⟩
  · rintro ⟨sm,⟨u,rep⟩,mean,reg,mass,cap⟩
    refine ⟨contMDiff_of_charts sm,mean,b.relativeDensity φ,contMDiff_of_charts reg,?_,mass,cap⟩
    rw [rep.relativeDensity_eq_ratio]
    exact rep.positive_density

theorem Rechart.chenHeData_iff [Fintype J] (r : a.Rechart J) (b : a.Potential)
    {q K : ℝ} {φ : X → ℝ} :
    (r.pull b).ChenHeData q K φ ↔ b.ChenHeData q K φ := by
  rw [(r.pull b).chenHeData_iff_relativeDensity,b.chenHeData_iff_relativeDensity,
    r.smooth_iff,r.admissible_iff,r.riemannianVolume]
  apply and_congr_right
  intro sm
  apply and_congr_right
  intro adm
  have reg : a.Twice φ := fun i => (sm i).of_le (by simp)
  rw [r.relativeDensity b reg (b.admissible_iff.mp adm).2,r.smooth_iff]
  obtain ⟨u,rep⟩ := adm
  rw [rep.relativeDensity_eq_ratio,r.differentialNorm b (b.smooth_ratio u)]

end Kahler.ComplexCover
