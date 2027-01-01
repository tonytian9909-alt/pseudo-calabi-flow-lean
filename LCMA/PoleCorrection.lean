module

public import Kahler.Dbar.SingularChartEstimate
public import Kahler.SingularCurvature
public import Kahler.PolePrimitive
import Kahler.LipschitzDbar

/-! # The singular solve in Tian–Zheng §3

Claim 3.11 and (3.22)–(3.23) on a coordinate ball. The input F can be
the product of the holomorphic factor with a real Lipschitz test. M is
a majorant after division by the curvature coefficient t. The same
conclusion follows either by testing the singular current directly or
by passing to the limit of regular solves.
-/
@[expose] public section
namespace LCMA
open Kahler MeasureTheory Metric
open Kahler.ComplexCoordinates Kahler.ComplexHessian
open Kahler.PotentialChart (complexify)
open scoped ContDiff ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The primitive solves the equation across the divisor. A single
nonzero value of h suffices. The majorant carries all constants. -/
def LogPoleEstimate (ν : Measure (ι → ℂ)) : Prop :=
  ∀ {z p : ι → ℂ} {R t b : ℝ} {P M : (ι → ℂ) → ℝ} {h F : (ι → ℂ) → ℂ},
    0 < Fintype.card ι → p ∈ ball z R →
    ContDiffOn ℝ ∞ P (ball z R) →
    (∀ y ∈ ball z R, (gram X Y (complexify P) y).PosDef) →
    0 < t → b ≤ 2 →
    (∀ y ∈ ball z R, ContDiffAt ℂ 2 h y) → h p ≠ 0 →
    LocallyLipschitzOn (ball z R) F → IntegrableOn M (ball z R) ν →
    (∀ᵐ y ∂ν.restrict (ball z R),
      dbarEnergy P F y * Real.exp (-dbarWeight P p h t b 0 y) ≤ t * M y) →
    ∃ u : (ι → ℂ) → ℂ, HasWeakDbar ν (ball z R) u (fun y j => dbar (X j) (Y j) F y) ∧
      IntegrableOn (fun y => ‖u y‖^2 * Real.exp (-dbarWeight P p h t b 0 y)) (ball z R) ν ∧
      (∫ y in ball z R, ‖u y‖^2 * Real.exp (-dbarWeight P p h t b 0 y) ∂ν) ≤
        ∫ y in ball z R, M y ∂ν

/-- The flow's C² input suffices even for this conclusion at ε = 0. -/
theorem pole_correction_of_C2 (ref : DemaillyC2 ι) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    LogPoleEstimate ν := by
  intro z p R t b P M h F hn hp smooth pos ht hb reg val lip mi bd
  exact (ref.dbarL2.changeHaar ν).pole_primitive hn hp smooth pos ht hb reg val lip mi bd

/-- Direct application to a singular weight, without a limiting primitive. -/
theorem pole_correction (ref : Demailly ι) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    LogPoleEstimate ν := by
  intro z p R t b P M h F hn hp smooth pos ht hb reg val lip mi bd
  have sm : ContDiffOn ℝ 2 P (ball z R) := smooth.of_le (by simp)
  obtain ⟨_,cur⟩ := dbarWeight_current volume sm reg hp val t hb
  have bound := ref.chart ν hn (weaklyPseudoconvex_ball z (pos_of_mem_ball hp)) smooth pos ht cur
  have meas := (dbarWeight_current ν sm reg hp val t hb).1.aestronglyMeasurable
  have data := lipschitz_weak_dbar ν isOpen_ball lip
  exact bound.solve_chart isOpen_ball smooth pos ht meas data.2.1 data.closed mi bd

end LCMA
