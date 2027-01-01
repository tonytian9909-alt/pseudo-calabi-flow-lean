module

public import Kahler.WeakDbar
public import Kahler.Polydisc
public import Kahler.Dbar.DbarEnergy
public import Kahler.TopFormVolume
import Kahler.DetDerivative
import Mathlib.Tactic.NormNum

/-! # Weighted ∂̄ estimate for closed forms on weakly pseudoconvex domains

Demailly, *Multiplier ideal sheaves and analytic methods in algebraic geometry*,
Corollary 5.3, in degree (n,1) on the trivial bundle. The metric has
potential P and the squared bundle norm is exp (−Ψ). In the coordinate
frame we place the holomorphic top form last, so no parity sign occurs
in the equation for the coefficients. The coordinate reduction also works for singular weights.
-/
@[expose] public section
namespace Kahler
open Metric MeasureTheory ComplexHessian ComplexCoordinates MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Solvability and estimate for one fixed weight. The distribution
uses ν and both energies use μ. -/
def DbarBound (ν μ : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (P Ψ : (ι → ℂ) → ℝ) (δ : ℝ) : Prop :=
    let A := gram X Y (complexify P)
    ∀ G : (ι → ℂ) → ι → ℂ, (∀ j, LocallyIntegrableOn (fun y => G y j) U ν) →
    DbarClosed ν U G → Integrable (topFormEnergy A Ψ (formEnergy P G)) μ →
    ∃ u : (ι → ℂ) → ℂ, HasWeakDbar ν U u G ∧
      Integrable (topFormEnergy A Ψ (fun y => ‖u y‖ ^ 2)) μ ∧
      (∫ y, topFormEnergy A Ψ (fun x => ‖u x‖ ^ 2) y ∂μ) ≤
        (1/δ) * ∫ y, topFormEnergy A Ψ (formEnergy P G) y ∂μ

/-- Weighted L² existence and estimate with explicit metric volume. The datum G is a weakly closed
(0,1)-form times the coordinate top form, with its actual squared norm
integrated against the metric volume. -/
def WeightedDbar (ν : Measure (ι → ℂ))
    (dV : Set (ι → ℂ) → ((ι → ℂ) → Matrix ι ι ℂ) → Measure (ι → ℂ)) : Prop :=
  ν.IsAddHaarMeasure → 0 < Fintype.card ι →
    ∀ U : Set (ι → ℂ), WeaklyPseudoconvex U →
    ∀ P : (ι → ℂ) → ℝ, ContDiffOn ℝ ∞ P U →
    let A := gram X Y (complexify P)
    (∀ y ∈ U, (A y).PosDef) →
    ∀ (δ : ℝ), 0 < δ → ∀ Ψ : (ι → ℂ) → ℝ, ContDiffOn ℝ 2 Ψ U →
    (∀ y ∈ U, (gram X Y (complexify Ψ) y - δ • A y).PosSemidef) →
    DbarBound ν (dV U A) U P Ψ δ

/-- The coordinate version uses det A times the chart measure. -/
def DbarL2 (ν : Measure (ι → ℂ)) : Prop := WeightedDbar ν (hermitianVolume ν)

variable {ν : Measure (ι → ℂ)} {z : ι → ℂ} {R δ : ℝ}
  {P Ψ M : (ι → ℂ) → ℝ} {F : (ι → ℂ) → ℂ} {G : (ι → ℂ) → ι → ℂ}

/-- Cancel the two determinant factors on an arbitrary open set.
The data may be closed without an a priori primitive. -/
theorem DbarBound.solve_chart {U : Set (ι → ℂ)}
    (solve : DbarBound ν (hermitianVolume ν U (gram X Y (complexify P))) U P Ψ δ)
    (op : IsOpen U) (smooth : ContDiffOn ℝ ∞ P U)
    (pos : ∀ y ∈ U, (gram X Y (complexify P) y).PosDef)
    (hd : 0 < δ) (reg : AEStronglyMeasurable Ψ (ν.restrict U))
    (loc : ∀ j, LocallyIntegrableOn (fun y => G y j) U ν) (closed : DbarClosed ν U G)
    (mi : IntegrableOn M U ν)
    (bd : ∀ᵐ y ∂ν.restrict U, formEnergy P G y * Real.exp (-Ψ y) ≤ δ * M y) :
    ∃ u : (ι → ℂ) → ℂ, HasWeakDbar ν U u G ∧
      IntegrableOn (fun y => ‖u y‖^2 * Real.exp (-Ψ y)) U ν ∧
      (∫ y in U, ‖u y‖^2 * Real.exp (-Ψ y) ∂ν) ≤ ∫ y in U, M y ∂ν := by
  let A := gram X Y (complexify P)
  have cont : ContinuousOn (fun y => (A y).det.re) U := by
    intro y hy
    have cv := (smooth_complexify smooth).contDiffAt (op.mem_nhds hy)
    exact (contDiffAt_det (contDiff_gram X Y cv (m := 0) (by simp))).continuousAt.re.continuousWithinAt
  have change := top_form_integral (ν := ν) (G := A)
    (cont.aemeasurable op.measurableSet) ((ae_restrict_mem op.measurableSet).mono pos) Ψ
  have int := formEnergy_integrable op (smooth.of_le (by norm_num)) pos reg loc
    (mi.const_mul δ) bd
  obtain ⟨u,hu,iu,le⟩ := solve G loc closed ((change (formEnergy P G)).1.mpr int)
  obtain ⟨iffU,mass⟩ := change (fun y => ‖u y‖ ^ 2)
  refine ⟨u,hu,iffU.mp iu,?_⟩
  have cmp := integral_mono_ae int (mi.const_mul δ) bd
  rw [integral_const_mul] at cmp
  rw [mass,(change (formEnergy P G)).2] at le
  refine le.trans ((mul_le_mul_of_nonneg_left cmp (div_nonneg zero_le_one hd.le)).trans_eq ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne',one_mul]


variable [ν.IsAddHaarMeasure]

/-- The exact-data estimate, including the cancellation of the two
determinants and division by the lower curvature bound. -/
theorem DbarL2.solve_weak (solve : DbarL2 ν) (hn : 0 < Fintype.card ι) (hr : 0 < R)
    (smooth : ContDiffOn ℝ ∞ P (ball z R))
    (pos : ∀ y ∈ ball z R, (gram X Y (complexify P) y).PosDef)
    (hd : 0 < δ) (reg : ContDiffOn ℝ 2 Ψ (ball z R))
    (curv : ∀ y ∈ ball z R,
      (gram X Y (complexify Ψ) y - δ • gram X Y (complexify P) y).PosSemidef)
    (hf : HasWeakDbar ν (ball z R) F G) (mi : IntegrableOn M (ball z R) ν)
    (bd : ∀ᵐ y ∂ν.restrict (ball z R), formEnergy P G y * Real.exp (-Ψ y) ≤ δ * M y) :
    ∃ u : (ι → ℂ) → ℂ, WeakHolomorphic ν (ball z R) (F - u) ∧
      IntegrableOn (fun y => ‖u y‖^2 * Real.exp (-Ψ y)) (ball z R) ν ∧
      (∫ y in ball z R, ‖u y‖^2 * Real.exp (-Ψ y) ∂ν) ≤ ∫ y in ball z R, M y ∂ν := by
  have bound := solve inferInstance hn _ (weaklyPseudoconvex_ball z hr) P smooth pos δ hd Ψ reg curv
  obtain ⟨u,hu,iu,le⟩ := bound.solve_chart isOpen_ball smooth pos hd
    (reg.continuousOn.aestronglyMeasurable measurableSet_ball) hf.2.1 hf.closed mi bd
  exact ⟨u,hf.sub hu,iu,le⟩

end Kahler
