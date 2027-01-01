module

public import LCMA.WeakEquation
public import Kahler.DirichletDual

/-! # Identifying −ρ f as a functional on the fixed Sobolev space

Tian–Zheng (1.2b) and §5.2, Step 1. On arbitrary energy tests the
source is evaluated by continuity. The L¹ integral formula is only
asserted on classical tests. Constants comparing dual norms are for
a fixed metric and play no role in the uniform modulus estimates.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "core" => b.dirichletCore w ν g
local notation "bg" => b.dirichletCore w ν b.origin
local notation "j" => EnergyCore.inclusion (core)

/-- The integrable source −ρ f extends continuously from classical tests
to the background energy space, whose norm includes the mass term. -/
def RepresentsSource (g : b.SameClass) (f : X → ℝ)
    (F : (bg).Space →L[ℝ] ℝ) : Prop :=
  Integrable f (g.val.probability ν) ∧
  ∀ ξ : a.Test, F ((bg).ofTest ξ) =
    ∫ x, ξ.val x * -(Real.exp (b.ratio g.val x) * f x) ∂b.probability ν

theorem RepresentsSource.unique {f : X → ℝ} {F G : (bg).Space →L[ℝ] ℝ}
    (hF : RepresentsSource w ν g f F) (hG : RepresentsSource w ν g f G) : F = G :=
  ContinuousLinearMap.ext fun z => isClosed_property (bg).denseRange_ofTest
    (isClosed_eq F.continuous G.continuous) (fun ξ => (hF.2 ξ).trans (hG.2 ξ).symm) z

theorem VariationalLaplacian.background_source {v : (core).Space} {f : X → ℝ}
    (h : VariationalLaplacian w ν v f) :
    ∃ F, RepresentsSource w ν g f F ∧
      ‖F‖ ≤ Real.sqrt (b.dirichletFactor g.val) * Real.sqrt (shiftedEnergy j 0 v v) := by
  obtain ⟨F,⟨test,cap⟩,_⟩ := b.existsUnique_background_source w ν g v
  have tested := (variationalLaplacian_iff w ν v f).mp h
  refine ⟨F,⟨h.1, fun ξ => ?_⟩,cap⟩
  rw [test, h.2, ← tested.distribution w ν ξ, tested.source w ξ]

theorem TestedLaplacian.bound_of_background_source {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) {F : (bg).Space →L[ℝ] ℝ}
    (hF : RepresentsSource w ν g f F) :
    EnergySourceBound w ν g f (‖F‖ * Real.sqrt (g.val.dirichletFactor b)) := by
  intro ξ
  have e : F ((bg).ofTest ξ) = -(∫ x, ξ.val x * f x ∂g.val.probability ν) := by
    rw [hF.2 ξ, ← h.source w ξ, h.distribution w ν ξ]
  have cap := F.le_opNorm ((bg).ofTest ξ)
  rw [Real.norm_eq_abs,e,abs_neg] at cap
  rw [mul_assoc]
  exact cap.trans (mul_le_mul_of_nonneg_left
    (b.dirichletCore_test_le w ν g b.origin ξ) (norm_nonneg F))

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y)

include p in
theorem TestedLaplacian.chartW12_iff_dual {u : H} {f : X → ℝ}
    (h : TestedLaplacian ν g u f) :
    a.ChartW12 ν u ↔ ∃! F, RepresentsSource w ν g f F := by
  constructor
  · intro hu
    obtain ⟨v,⟨_,hv⟩,_⟩ := h.energyRepresentative w ν p hu
    obtain ⟨F,hF,_⟩ := hv.background_source w ν
    exact ⟨F,hF,fun G hG => hG.unique w ν hF⟩
  · rintro ⟨F,hF,_⟩
    exact h.chartW12 w ν p (mul_nonneg (norm_nonneg F) (Real.sqrt_nonneg _))
      (h.bound_of_background_source w ν hF)

end LCMA
