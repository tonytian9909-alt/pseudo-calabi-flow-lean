module

public import Kahler.Dbar.DbarEstimate
import Kahler.LipschitzDbar
public import Kahler.Dbar.DbarWeight
public import Kahler.HolomorphicError
import Kahler.HolomorphicNull
import Kahler.WeylDbar
import Mathlib.Tactic.Positivity

/-! # Holomorphic correction under a logarithmic pole

The nonsingular solves have a common majorant. Passing to a holomorphic
limit preserves the upper bound without a loss depending on the pole.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Filter Topology ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {z p : ι → ℂ} {R t b : ℝ} {P M : (ι → ℂ) → ℝ} {h F : (ι → ℂ) → ℂ}

/-- Squared norm of the almost everywhere derivative, with the
same metric convention as the data in Demailly's theorem. -/
noncomputable def dbarEnergy (P : (ι → ℂ) → ℝ) (F : (ι → ℂ) → ℂ) :=
  formEnergy P (fun y j => dbar (X j) (Y j) F y)

/-- Correct F by solving with weights regularized at scale 1/(n+1).
The right hand side may be any common integrable majorant. -/
theorem DbarL2.correction (solve : DbarL2 ν)
    (hn : 0 < Fintype.card ι) (hR : 0 < R) (hp : p ∈ ball z R)
    (smooth : ContDiffOn ℝ ∞ P (ball z R))
    (pos : ∀ y ∈ ball z R, (gram X Y (complexify P) y).PosDef)
    (ht : 0 < t) (hb : b ≤ 2)
    (reg : ∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) (val : h p ≠ 0)
    (lip : LocallyLipschitzOn (ball z R) F) (int : IntegrableOn M (ball z R) ν)
    (bd : ∀ᵐ y ∂ν.restrict (ball z R),
      dbarEnergy P F y * Real.exp (-dbarWeight P p h t b 0 y) ≤ t * M y) :
    ∃ g : (ι → ℂ) → ℂ, (∀ y ∈ ball z R, ContDiffAt ℂ 2 g y) ∧
      let ρ y := Real.exp (-dbarWeight P p h t b 0 y)
      IntegrableOn (fun y => ‖F y - g y‖^2 * ρ y) (ball z R) ν ∧
      (∫ y in ball z R, ‖F y - g y‖^2 * ρ y ∂ν) ≤ ∫ y in ball z R, M y ∂ν := by
  have := Fintype.card_pos_iff.mp hn
  let U := ball z R
  let ε (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Ψ := dbarWeight P p h t b
  let ρ (n : ℕ) (y : ι → ℂ) := Real.exp (-Ψ (ε n) y)
  have nz := holomorphic_ae_ne ν reg hp val
  refine holomorphic_error_limit ν (ρ := ρ) isOpen_ball lip.continuousOn
    (fun _ _ _ => (Real.exp_pos _).le) ?_ ?_ ?_
  · filter_upwards [nz] with y hy using dbarWeight_limit P p t b hy small
  · intro x hx
    obtain ⟨V,hV,c,hc,lo⟩ := dbarWeight_lower p t hb
      (smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)) (reg x hx).continuousAt
    exact ⟨V,hV,c,hc,fun n => lo (ε n) (he n)
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩
  intro n
  have curv (y) (hy : y ∈ U) := dbarWeight_curvature p t hb (he n)
    ((smooth.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num)) (reg y hy)
  have major : ∀ᵐ y ∂ν.restrict U, dbarEnergy P F y * ρ n y ≤ t * M y := by
    filter_upwards [ae_restrict_mem measurableSet_ball,bd,nz] with y hy cap ne
    have nn : 0 ≤ dbarEnergy P F y := formEnergy_nonneg (pos y hy) _
    have mono := dbarWeight_mono P p t hb
      (show 0 < ‖h y‖ ^ 2 + 0 by simpa using pow_pos (norm_pos_iff.mpr ne) 2) (he n).le
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg mono)) nn).trans cap
  have data := lipschitz_weak_dbar ν isOpen_ball lip
  obtain ⟨u,weak,ii,upper⟩ := solve.solve_weak hn hR smooth pos ht (Ψ := Ψ (ε n))
    (fun y hy => (curv y hy).1.contDiffWithinAt) (fun y hy => (curv y hy).2) data int major
  obtain ⟨g,dg,eq⟩ := weak.representative isOpen_ball hn
  have err : (fun y => ‖F y - g y‖ ^ 2 * ρ n y) =ᵐ[ν.restrict U]
      (fun y => ‖u y‖ ^ 2 * ρ n y) := by
    filter_upwards [eq] with y hgy
    rw [hgy,Pi.sub_apply,sub_sub_cancel]
  exact ⟨g,dg,ii.congr err.symm,(integral_congr_ae err).trans_le upper⟩

end Kahler
