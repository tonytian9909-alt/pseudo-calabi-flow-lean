module

public import Kahler.SpeedDual
public import Kahler.TangentMetric
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # The Riemannian length of a scalar differential

The tangent norm is that of the real metric, with the factor of two
in its quadratic form. The cotangent norm is the corresponding operator
norm. The comparison with the complex gradient is an equality.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Bundle
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  {f : M → ℝ} {n : ℕ∞ω}

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

/-- A scalar test inherits its chart regularity on the real manifold. -/
theorem contMDiff_of_charts (hf : ∀ i, ContDiffOn ℝ n (f ∘ a.e i) (a.e i).source) :
    letI := a.realAtlas
    ContMDiff J 𝓘(ℝ) n f := by
  let := a.realAtlas
  intro x
  rw [contMDiffAt_iff]
  have reg := (hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))
  exact ⟨((a.e _).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr reg.continuousAt,
    reg.contDiffWithinAt⟩

/-- Evaluate the intrinsic differential in the preferred chart. -/
theorem mfderiv_apply_of_charts (hn : 1 ≤ n)
    (hf : ∀ i, ContDiffOn ℝ n (f ∘ a.e i) (a.e i).source) (x : M) :
    letI := a.realAtlas
    ∀ v : TangentSpace J x, tangentSpaceCastModel 𝓘(ℝ) (f x) (mfderiv J 𝓘(ℝ) f x v) =
      fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) (tangentSpaceCastModel J x v) := by
  let := a.realAtlas
  intro v
  have hd : MDifferentiableAt J 𝓘(ℝ) f x :=
    (contMDiff_of_charts hf x).mdifferentiableAt (zero_lt_one.trans_le hn).ne'
  rw [hd.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem Twice.contMDiff (hf : a.Twice f) :
    letI := a.realAtlas
    ContMDiff J 𝓘(ℝ) 2 f :=
  contMDiff_of_charts hf

theorem Twice.mfderiv_apply (hf : a.Twice f) (x : M) :
    letI := a.realAtlas
    ∀ v : TangentSpace J x, tangentSpaceCastModel 𝓘(ℝ) (f x) (mfderiv J 𝓘(ℝ) f x v) =
      fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) (tangentSpaceCastModel J x v) :=
  mfderiv_apply_of_charts (by norm_num) hf x

namespace Potential
variable [DecidableEq ι] (k : a.Potential)

/-- Norm of the differential for the Riemannian structure of k. -/
noncomputable def differentialNorm (f : M → ℝ) (x : M) : ℝ :=
  letI := a.realAtlas
  letI := k.tangentMetric
  ‖(tangentSpaceCastModel 𝓘(ℝ) (f x)).toContinuousLinearMap.comp (mfderiv J 𝓘(ℝ) f x)‖

theorem differentialNorm_eq_of_charts (hn : 1 ≤ n)
    (hf : ∀ i, ContDiffOn ℝ n (f ∘ a.e i) (a.e i).source) (x : M) :
    k.differentialNorm f x = Real.sqrt 2 * k.length f x := by
  let := a.realAtlas
  let := k.tangentMetric
  let D := (tangentSpaceCastModel 𝓘(ℝ) (f x)).toContinuousLinearMap.comp (mfderiv J 𝓘(ℝ) f x)
  have eq (v : TangentSpace J x) : D v =
      fderiv ℝ (f ∘ a.e (a.index x)) (a.point x) (tangentSpaceCastModel J x v) :=
    mfderiv_apply_of_charts hn hf x v
  have diff := ((hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))).differentiableAt
    (zero_lt_one.trans_le hn).ne'
  change ‖D‖ = _
  apply le_antisymm
  · have hp := mul_nonneg (Real.sqrt_nonneg 2) (k.length_nonneg f x)
    refine D.opNorm_le_bound hp fun v => ?_
    rw [Real.norm_eq_abs, eq, k.tangent_norm]
    exact (k.speed_bound_iff_at (a.point_mem x) diff hp).mpr le_rfl _
  · refine (k.speed_bound_iff_at (a.point_mem x) diff (norm_nonneg D)).mp fun v => ?_
    have bound := D.le_opNorm ((tangentSpaceCastModel J x).symm v)
    rw [Real.norm_eq_abs, eq, k.tangent_norm, ContinuousLinearEquiv.apply_symm_apply] at bound
    exact bound

theorem differentialNorm_eq (hf : a.Twice f) (x : M) :
    k.differentialNorm f x = Real.sqrt 2 * k.length f x :=
  k.differentialNorm_eq_of_charts (by norm_num) hf x

end Potential
end Kahler.ComplexCover
