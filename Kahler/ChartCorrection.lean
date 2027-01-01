module

public import Kahler.Dbar.DbarCorrection
public import Kahler.SlopeEnergy
public import Kahler.SmoothPotential
import Kahler.Dbar.DbarProduct
import Kahler.HolomorphicNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Correction of a real test times a holomorphic function

Use the original metric k for the ∂̄ solve. Its curvature coefficient
is c l². The squared gradient contributes l²/2, so the cost is 1/(2c).
All integrals in this file are in coordinates, before normalization.
-/

@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Metric ComplexCoordinates ComplexHessian

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {i : κ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {z p : ι → ℂ} {R c l b : ℝ}
  {h : (ι → ℂ) → ℂ} {v g : X → ℝ}

/-- The cancellation of the spatial scale takes place pointwise. -/
private theorem slope_cost {L G W : ℝ} (hc : 0 < c) (hw : 0 ≤ W)
    (bound : L ≤ (l * G)^2 / 2) :
    L * W ≤ c*l^2 * (1/c/2 * (G^2 * W)) := by
  refine (mul_le_mul_of_nonneg_right bound hw).trans_eq ?_
  field_simp

/-- The unnormalized numerator estimate in (3.23). No minimizing
property is used. The majorant is measured with the original weight. -/
theorem correct_slope (solve : DbarL2 ν) (hn : 0 < Fintype.card ι) (sm : k.Smooth)
    (hR : 0 < R) (sub : ball z R ⊆ (a.e i).source) (hp : p ∈ ball z R)
    (hc : 0 < c) (hl : 0 < l) (hb : b ≤ 2)
    (reg : ∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) (val : h p ≠ 0)
    (hv : Continuous v) (hg : Continuous g) (nn : ∀ x, 0 ≤ g x)
    (slope : SlopeBound (fun x y => l * k.chartDistance x y) v g)
    (int : IntegrableOn (fun y => g (a.e i y)^2 *
      scaledWeight (fun x => c*l^2 * k.v i x) p 0 b h y) (ball z R) ν) :
    ∃ f : (ι → ℂ) → ℂ, (∀ y ∈ ball z R, ContDiffAt ℂ 2 f y) ∧
      let ρ y := Real.exp (-dbarWeight (k.v i) p h (c*l^2) b 0 y)
      let err y := ‖h y * (v (a.e i y) : ℂ) - f y‖ ^ 2 * ρ y
      IntegrableOn err (ball z R) ν ∧ (∫ y in ball z R, err y ∂ν) ≤
        1/c/2 * ∫ y in ball z R, g (a.e i y)^2 *
          scaledWeight (fun x => c*l^2 * k.v i x) p 0 b h y ∂ν := by
  let F y := h y * (v (a.e i y) : ℂ)
  let W := scaledWeight (fun x => c*l^2 * k.v i x) p 0 b h
  let M y := 1/c/2 * (g (a.e i y)^2 * W y)
  have lip : LocallyLipschitzOn (ball z R) F :=
    locallyLipschitzOn_mul_holomorphic reg ((k.slope_locallyLipschitzOn hv hg nn slope hl i).mono sub)
  have bd : ∀ᵐ y ∂ν.restrict (ball z R),
      dbarEnergy (k.v i) F y * Real.exp (-dbarWeight (k.v i) p h (c*l^2) b 0 y) ≤
        c*l^2 * M y := by
    filter_upwards [ae_restrict_mem measurableSet_ball,holomorphic_ae_ne ν reg hp val,
      k.slope_energy ν hv hg nn slope hl sub] with y hy ne energy
    have e : dbarEnergy (k.v i) F y = ‖h y‖^2 * k.localGradientSq (v ∘ a.e i) i y :=
      k.dbarNormSq_mul_holomorphic i ((reg y hy).differentiableAt (by decide)) energy.1
    rw [e,mul_comm (‖h y‖^2),mul_assoc,dbarWeight_cancel _ _ _ _ ne]
    exact slope_cost hc (scaledWeight_nonneg _ _ _ _ _ _) energy.2
  obtain ⟨f,df,ii,le⟩ := solve.correction hn hR hp ((sm i).mono sub)
    (fun y hy => k.positive _ y (sub hy)) (by positivity) hb reg val lip
    (int.const_mul (1/c/2)) bd
  exact ⟨f,df,ii,le.trans_eq (integral_const_mul _ _)⟩

end Kahler.ComplexCover.Potential
