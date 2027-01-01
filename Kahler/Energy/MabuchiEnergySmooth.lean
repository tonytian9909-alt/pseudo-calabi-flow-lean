module

public import Kahler.PathDistance.D1Energy
import Kahler.SmoothTimeIntegral
import Kahler.ClosedAubinVariation
import Kahler.JointHessian
import Kahler.DetDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smoothness of the Aubin–Mabuchi normalization

The moving average of the velocity extends smoothly up to each endpoint
in the one-sided sense. In particular, subtracting the energy leaves the
class of jointly smooth paths unchanged.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set ComplexCoordinates
open scoped ContDiff Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}

/-- Chartwise smooth volume ratios on parameter sets, including their boundary. -/
theorem joint_exp_ratio_smooth (hb : b.Smooth) {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : Set T} {u : T → a.Potential} {φ : T → M → ℝ}
    (rep : ∀ t ∈ D, b.Represents (u t) (φ t))
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => φ z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => Real.exp (b.ratio (u z.1) (a.e i z.2)))
      (D ×ˢ (a.e i).source) := by
  let U := D ×ˢ (a.e i).source
  have det : ContDiff ℝ ∞ (fun A : Matrix ι ι ℂ => A.det.re) := by
    refine contDiff_iff_contDiffAt.mpr fun A => ?_
    exact Complex.reCLM.contDiff.contDiffAt.comp A
      (MatrixCalculus.contDiffAt_det contDiffAt_id)
  have dens (v : T → a.Potential)
      (sm : ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => (v z.1).v i z.2) U) :
      ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => ((v z.1).metric i z.2).det.re) U :=
    det.comp_contDiffOn (ComplexHessian.joint_gram_on X Y
      (f := fun t => (v t).localPotential i) (a.e i).open_source
      ((PotentialChart.smooth_complexify sm).of_le (by simp)))
  have base : ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => b.v i z.2) U :=
    (hb i).comp contDiffOn_snd (fun _ hz => hz.2)
  have pot : ContDiffOn ℝ ∞ (fun z : T × (ι → ℂ) => (u z.1).v i z.2) U :=
    ((reg i).add base).congr fun z hz => sub_eq_iff_eq_add.mp (rep _ hz.1 i _ hz.2)
  exact ((dens u pot).div (dens (fun _ => b) base)
    (fun _ hz => (b.density_pos i _ hz.2).ne')).congr fun _ hz => b.exp_ratio _ hz.2

section Moving
variable {X : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem smooth_integral_of_joint (hb : b.Smooth) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {l r : ℝ} (lt : l < r) {u : ℝ → a.Potential} {φ f : ℝ → X → ℝ}
    (rep : ∀ t ∈ Icc l r, b.Represents (u t) (φ t))
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => φ z.1 (a.e i z.2))
      (Icc l r ×ˢ (a.e i).source))
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => f z.1 (a.e i z.2))
      (Icc l r ×ˢ (a.e i).source)) :
    ContDiffOn ℝ ∞ (fun t => ∫ x, f t x ∂(u t).probability ν) (Icc l r) := by
  refine (a.smooth_integral_Icc (b.probability ν) lt
    (f := fun t x => Real.exp (b.ratio (u t) x) * f t x)
    (fun i => (joint_exp_ratio_smooth hb rep reg i).mul (hf i))).congr fun t ht => ?_
  rw [(rep t ht).probability_ratio a.cutoffs ν]
  exact integral_exp_density (b.continuous_ratio _) (f t)

namespace DarvasPath
variable (p : b.DarvasPath ν)

/-- First variation including both endpoints. -/
theorem energy_derivWithin {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt p.energy (∫ x, p.velocity t x ∂(p.u t).probability ν) (Icc 0 1) t :=
  b.aubinMabuchi_derivWithin_of_joint ν (convex_Icc _ _) (uniqueDiffOn_Icc zero_lt_one)
    p.rep (fun i => (p.smooth i).of_le (by simp)) ht (p.deriv t ht)

theorem energy_smooth (hb : b.Smooth) : ContDiffOn ℝ ∞ p.energy (Icc 0 1) := by
  have uq := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1)
  refine (contDiffOn_infty_iff_derivWithin uq).mpr
    ⟨fun _ ht => (p.energy_derivWithin ht).differentiableWithinAt, ?_⟩
  have speed (i : κ) : ContDiffOn ℝ ∞
      (fun z : ℝ × (ι → ℂ) => p.velocity z.1 (a.e i z.2))
      (Icc (0:ℝ) 1 ×ˢ (a.e i).source) :=
    (joint_time_derivative (U := p.φ) (a := a) zero_lt_one p.smooth i).congr fun z hz =>
      ((p.deriv z.1 hz.1 _).derivWithin (uq z.1 hz.1)).symm
  exact (smooth_integral_of_joint hb ν zero_lt_one p.rep p.smooth
    (f := p.velocity) speed).congr fun t ht => (p.energy_derivWithin ht).derivWithin (uq t ht)

end DarvasPath
end Moving
end Kahler.ComplexCover.Potential
