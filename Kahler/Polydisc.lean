module

public import Kahler.ConvexLevi
import Kahler.ConvexExhaustion

/-! # Weak pseudoconvexity in complex coordinates

Use a smooth plurisubharmonic exhaustion with compact sublevel sets.
This does not require a regular boundary or completeness of a given metric.
-/
@[expose] public section
namespace Kahler
open Set Metric ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped ContDiff ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate domain with a smooth plurisubharmonic exhaustion. -/
structure WeaklyPseudoconvex (U : Set (ι → ℂ)) : Prop where
  isOpen : IsOpen U
  isConnected : IsConnected U
  exhaustion : ∃ ρ : (ι → ℂ) → ℝ, ContDiffOn ℝ ∞ ρ U ∧
    (∀ x ∈ U, (gram X Y (complexify ρ) x).PosSemidef) ∧
    ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ c}

/-- On the sup norm ball take ρ(x) = ∑ᵢ (R² − |xᵢ − zᵢ|²)⁻¹. -/
theorem weaklyPseudoconvex_ball (z : ι → ℂ) {R : ℝ} (hr : 0 < R) :
    WeaklyPseudoconvex (ball z R) := by
  let g (i : ι) (x : ι → ℂ) := R^2 - ‖x i - z i‖^2
  have dom (x : ι → ℂ) : x ∈ ball z R ↔ ∀ i, 0 < g i x := by
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    exact forall_congr' fun i => ((sq_lt_sq₀ (norm_nonneg (x i - z i)) hr.le).symm.trans
      sub_pos.symm)
  have sm (i) : ContDiff ℝ ∞ (g i) := contDiff_const.sub
    (((contDiff_apply ℝ (fun _ : ι => ℂ) i).sub contDiff_const).norm_sq ℂ)
  have cv := convex_ball z R
  have cc (i) : ConcaveOn ℝ (ball z R) (g i) := by
    let p : (ι → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj i
    have h : ConvexOn ℝ (ball z R) (fun x => ‖x i - z i‖) := by
      simp_rw [← dist_eq_norm]
      exact ((convexOn_univ_dist (z i)).comp_affineMap p.toAffineMap).subset
        (fun _ _ => mem_univ _) cv
    exact (concaveOn_const (R^2) cv).sub (h.pow (fun _ _ => norm_nonneg _) 2)
  obtain ⟨smooth,convex,compact⟩ := reciprocal_exhaustion g isBounded_ball cv dom
    (fun i => (sm i).continuous) (fun i => (sm i).contDiffOn) cc
  refine ⟨isOpen_ball,cv.isConnected ⟨z,mem_ball_self hr⟩,_,smooth,?_,compact⟩
  intro x hx
  exact gram_posSemidef_of_convexOn isOpen_ball convex hx
    ((smooth.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp))

end Kahler
