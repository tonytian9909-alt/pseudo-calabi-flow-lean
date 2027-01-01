module

public import Kahler.Dbar.DbarCorrection
import Kahler.Dbar.DbarDistribution
import Kahler.Dbar.DbarProduct
import Kahler.LipschitzDbar

/-! # A weak primitive at a logarithmic pole from regular weights

The holomorphic error limit lives on the full ball. Subtracting it
from the datum preserves the weak derivative even across the divisor.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff ComplexOrder Distributions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)}
  {U : Set (ι → ℂ)} {F g : (ι → ℂ) → ℂ} {G : (ι → ℂ) → ι → ℂ}

/-- Removing a weakly holomorphic summand leaves the weak ∂̄ unchanged.
Only the local integrability supplied by the weak equations is needed. -/
theorem HasWeakDbar.sub_weakHolomorphic (data : HasWeakDbar ν U F G)
    (op : IsOpen U) (hol : WeakHolomorphic ν U g) : HasWeakDbar ν U (F - g) G := by
  let Ω : TopologicalSpace.Opens (ι → ℂ) := ⟨U, op⟩
  have eq : DistributionDbarEq ν Ω F G := ((hasWeakDbar_iff_distribution op).mp data).2.2
  refine (hasWeakDbar_iff_distribution op).mpr ⟨data.1.sub hol.1, data.2.1, fun j => ?_⟩
  have zero : distributionDbar j (Distribution.ofFun Ω g ν ⊤) = 0 := by
    apply distribution_eq_iff_pair.mpr
    intro ψ
    rw [distributionPair_dbar_ofFun (Ω := Ω) hol.1]
    exact (congrArg Neg.neg (hol.2 j ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset)).trans
      (by simp [distributionPair])
  have sub (S T : 𝓓'(Ω, ℂ)) :
      distributionDbar j (S - T) = distributionDbar j S - distributionDbar j T := by
    simp only [distributionDbar, map_sub, smul_sub]
    rw [← add_sub_add_comm, smul_sub]
  rw [sub_eq_add_neg, Distribution.ofFun_add (Ω := Ω) data.1 hol.1.neg, Distribution.ofFun_neg,
    ← sub_eq_add_neg, sub, zero, sub_zero, eq j]

variable [ν.IsAddHaarMeasure]

/-- The classical Cauchy–Riemann equations imply the weak equations. -/
theorem weakHolomorphic_of_contDiffAt (op : IsOpen U)
    (reg : ∀ y ∈ U, ContDiffAt ℂ 1 g y) : WeakHolomorphic ν U g := by
  have lip : LocallyLipschitzOn U g := by
    intro y hy
    obtain ⟨K,V,hV,bound⟩ := (reg y hy).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,bound⟩
  have data := lipschitz_weak_dbar ν op lip
  refine ⟨data.1, fun j ψ smooth compact sub => ?_⟩
  apply neg_eq_zero.mp
  rw [← data.2.2 j ψ smooth compact sub]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem op.measurableSet] with y hy
  rw [dbar_holomorphic ((reg y hy).differentiableAt one_ne_zero), zero_mul, Pi.zero_apply]

variable {z p : ι → ℂ} {R t b : ℝ} {P M : (ι → ℂ) → ℝ} {h : (ι → ℂ) → ℂ}

/-- Solve for ∂̄F with the singular weight by taking a limit of regular
solves. The energy bound keeps the original majorant and coefficient. -/
theorem DbarL2.pole_primitive (solve : DbarL2 ν)
    (hn : 0 < Fintype.card ι) (hp : p ∈ ball z R)
    (smooth : ContDiffOn ℝ ∞ P (ball z R))
    (pos : ∀ y ∈ ball z R, (gram X Y (complexify P) y).PosDef)
    (ht : 0 < t) (hb : b ≤ 2)
    (reg : ∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) (val : h p ≠ 0)
    (lip : LocallyLipschitzOn (ball z R) F) (mi : IntegrableOn M (ball z R) ν)
    (bd : ∀ᵐ y ∂ν.restrict (ball z R),
      dbarEnergy P F y * Real.exp (-dbarWeight P p h t b 0 y) ≤ t * M y) :
    ∃ u : (ι → ℂ) → ℂ, HasWeakDbar ν (ball z R) u (fun y j => dbar (X j) (Y j) F y) ∧
      IntegrableOn (fun y => ‖u y‖^2 * Real.exp (-dbarWeight P p h t b 0 y)) (ball z R) ν ∧
      (∫ y in ball z R, ‖u y‖^2 * Real.exp (-dbarWeight P p h t b 0 y) ∂ν) ≤
        ∫ y in ball z R, M y ∂ν := by
  obtain ⟨g,dg,energy⟩ := solve.correction hn (pos_of_mem_ball hp) hp smooth pos ht hb reg val lip mi bd
  refine ⟨F - g, (lipschitz_weak_dbar ν isOpen_ball lip).sub_weakHolomorphic isOpen_ball ?_, energy⟩
  exact weakHolomorphic_of_contDiffAt isOpen_ball fun y hy => (dg y hy).of_le (by decide)

end Kahler
