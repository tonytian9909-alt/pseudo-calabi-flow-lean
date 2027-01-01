module

public import Kahler.ProductGeometry.ProductGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! # Laplacian for a scaled base times a line

The product density cρ is allowed any fixed positive scale c. For a
joint C² test the horizontal scale contributes ℓ⁻². There are no mixed
terms in the trace, even when the test is not a product of functions.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ : E → ℝ} {V : E × ℝ → ℝ}
  {x : E} {s l c : ℝ}

theorem coordinateLaplacian_prod (hl : 0 < l) (hc : 0 < c)
    (pos : ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → 0 < B y v v)
    (hb : DifferentiableAt ℝ B x) (hr : DifferentiableAt ℝ ρ x) (hp : 0 < ρ x)
    (hv : ContDiffAt ℝ 2 V (x,s)) :
    coordinateLaplacian (fun p : E × ℝ => productMetricForm l (B p.1))
      (fun p => c * ρ p.1) V (x,s) =
      (l^2)⁻¹ * coordinateLaplacian B ρ (fun y => V (y,s)) x +
        deriv (deriv (fun t => V (x,t))) s := by
  let F := metricFlux (fun p : E × ℝ => productMetricForm l (B p.1))
    (fun p => c * ρ p.1) V
  have df : DifferentiableAt ℝ F (x,s) := by
    refine differentiableAt_metricFlux ?_
      (differentiableAt_productMetricForm l (hb.comp (x,s) differentiableAt_fst))
      ((hr.comp (x,s) differentiableAt_fst).const_mul c) hv
    exact (continuousAt_fst.tendsto.eventually pos).mono fun _ h => productMetricForm_pos hl h
  let W (y : E) := V (y,s)
  have hw : ContDiffAt ℝ 2 W x := hv.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have dh := differentiableAt_metricFlux pos hb hr hw
  have space : (fun y => (F (y,s)).1) =ᶠ[𝓝 x] (c * (l^2)⁻¹) • metricFlux B ρ W := by
    filter_upwards [pos, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (hv.eventually (by simp))] with y hy dy
    simp only [id_eq] at dy
    dsimp only [F, metricFlux, Pi.smul_apply, Prod.smul_fst]
    rw [metricGradient_prod hl hy (dy.differentiableAt (by norm_num))]
    dsimp only [W]
    rw [smul_smul, smul_smul, mul_right_comm]
  have line : (fun t => (F (x,t)).2) =ᶠ[𝓝 s]
      fun t => (c * ρ x) * deriv (fun r => V (x,r)) t := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (hv.eventually (by simp))] with t dt
    simp only [id_eq] at dt
    dsimp only [F, metricFlux, Prod.smul_snd]
    rw [metricGradient_prod hl pos.self_of_nhds (dt.differentiableAt (by norm_num))]
    rfl
  change LinearMap.trace ℝ _ (fderiv ℝ F (x,s)).toLinearMap / (c * ρ x) = _
  rw [trace_fderiv_prod df, space.fderiv_eq, line.deriv_eq, fderiv_const_smul dh,
    deriv_const_mul_field]
  change (LinearMap.trace ℝ E ((c * (l^2)⁻¹) • (fderiv ℝ (metricFlux B ρ W) x).toLinearMap) +
    c * ρ x * _) / (c * ρ x) = (l^2)⁻¹ * coordinateLaplacian B ρ W x + _
  rw [map_smul, smul_eq_mul, coordinateLaplacian]
  field_simp

end Kahler
