module

public import Kahler.CurveSpeed
public import Kahler.CurveDerivative
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Velocity of a C¹ curve in a product chart -/
@[expose] public section
namespace Kahler.ComplexCover
open scoped Manifold

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)
  {γ : ℝ → M} {σ : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => ModelWithCorners.prod J 𝓘(ℝ)

theorem product_velocity (uniq : UniqueDiffWithinAt ℝ S t) :
    letI := a.realAtlas
    ContMDiffWithinAt 𝓘(ℝ) J 1 γ S t → ContDiffWithinAt ℝ 1 σ S t →
    tangentSpaceCastModel P (γ t, σ t)
        (mfderivWithin 𝓘(ℝ) P (fun r => (γ r,σ r)) S t 1) =
      (derivWithin ((a.e (a.index (γ t))).symm ∘ γ) S t, derivWithin σ S t) := by
  let := a.realAtlas
  intro reg ds
  have d := reg.prodMk (contMDiffWithinAt_iff_contDiffWithinAt.mpr ds)
  have cc := (a.contMDiffOn_coord (a.index (γ t))).contMDiffAt
    ((a.e _).open_target.mem_nhds (a.mem _))
  have dc := contMDiffWithinAt_iff_contDiffWithinAt.mp (cc.comp_contMDiffWithinAt t reg)
  have v := ((dc.differentiableWithinAt one_ne_zero).hasDerivWithinAt.prodMk
    (ds.differentiableWithinAt one_ne_zero).hasDerivWithinAt).derivWithin uniq
  rw [← modelWithCornersSelf_prod] at d ⊢
  rw [(d.mdifferentiableWithinAt one_ne_zero).mfderivWithin, modelWithCornersSelf_coe,
    Set.range_id, Set.inter_univ]
  exact v

end Kahler.ComplexCover
