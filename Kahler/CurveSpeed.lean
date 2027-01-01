module

public import Kahler.CurveTransition
public import Kahler.TangentMetric
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Kahler.CurveDerivative

/-! # Coordinate speed as a norm on tangent velocities

The preferred chart may change along a path. Work in one chart near
each time and use the transition identity before proving continuity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Filter Manifold MeasureTheory
open scoped Bundle Topology Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)
  {γ : ℝ → X} {s : Set ℝ} {t : ℝ}

local notation "J" => 𝓘(ℝ, ι → ℂ)

def curveSpeed (γ : ℝ → X) (s : Set ℝ) (t : ℝ) :=
  k.speed (a.index (γ t)) (a.point (γ t))
    (derivWithin ((a.e (a.index (γ t))).symm ∘ γ) s t)

theorem curveSpeed_nonneg (γ : ℝ → X) (s : Set ℝ) (t : ℝ) :
    0 ≤ k.curveSpeed γ s t := k.speed_nonneg _ _ _

theorem eNorm_velocity :
    letI := a.realAtlas
    letI := k.tangentMetric
    MDifferentiableWithinAt 𝓘(ℝ) J γ s t →
    ‖mfderivWithin 𝓘(ℝ) J γ s t 1‖ₑ = ENNReal.ofReal (k.curveSpeed γ s t) := by
  let := a.realAtlas
  let := k.tangentMetric
  intro h
  rw [← ofReal_norm,k.tangent_norm,curve_derivative h]
  rfl

/-- Express the speed using any local lift and its velocity. -/
theorem curveSpeed_eq {i : κ} {v : ι → ℂ} (ht : t ∈ s) (uniq : UniqueDiffWithinAt ℝ s t)
    (hi : γ t ∈ (a.e i).target) (hc : ContinuousWithinAt γ s t)
    (hd : HasDerivWithinAt ((a.e i).symm ∘ γ) v s t) :
    k.curveSpeed γ s t = k.speed i ((a.e i).symm (γ t)) v :=
  (k.speed_curve_transition ht uniq hi (a.mem _) hc hd).symm

theorem continuousOn_curveSpeed (uniq : UniqueDiffOn ℝ s) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ) J 1 γ s → ContinuousOn (k.curveSpeed γ s) s := by
  let := a.realAtlas
  intro reg t ht
  let i := a.index (γ t)
  let z := (a.e i).symm ∘ γ
  let U := s ∩ γ ⁻¹' (a.e i).target
  have near (r) (hr : r ∈ U) : γ ⁻¹' (a.e i).target ∈ 𝓝[s] r :=
    reg.continuousOn r hr.1 ((a.e i).open_target.mem_nhds hr.2)
  have uu : UniqueDiffOn ℝ U :=
    fun r hr => (uniqueDiffWithinAt_inter' (near r hr)).mpr (uniq r hr.1)
  have d : ContDiffOn ℝ 1 z U := contMDiffOn_iff_contDiffOn.mp
    ((a.contMDiffOn_coord i).comp' reg)
  have vel := d.continuousOn_derivWithin uu le_rfl
  have c : ContinuousOn (fun r => k.speed i (z r) (derivWithin z U r)) U := by
    intro r hr
    exact (k.continuousAt_speed ((a.e i).map_target hr.2) (derivWithin z U r)).tendsto.comp
      ((d.continuousOn r hr).prodMk_nhds (vel r hr))
  have ct : ContinuousOn (k.curveSpeed γ s) U := by
    refine c.congr fun r hr => k.curveSpeed_eq hr.1 (uniq r hr.1) hr.2
      (reg.continuousOn r hr.1) ?_
    exact ((d.differentiableOn one_ne_zero r hr).hasDerivWithinAt).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (near r hr))
  have mem : t ∈ U := ⟨ht,a.mem _⟩
  exact (ct t mem).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (near t mem))

end Kahler.ComplexCover.Potential
