module

public import Kahler.Heat.CylinderMean
public import Kahler.RicciHalfBall
public import Kahler.ChartLinked
import Kahler.MeanScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the Li–Schoen mean value inequality to a zeroth-order inequality

Apply the compact-cylinder estimate to the exponential lift. Integrating
on the smaller cylinder and comparing ball volumes recovers the estimate
for the original scalar subsolution.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [Fintype κ] [CompactSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- A scale-independent estimate for nonnegative W. The zeroth-order
coefficient in the complex Laplacian convention is α²l²/2. -/
theorem LiSchoen.subsolution (ls : a.LiSchoen) (balls : a.RicciBalls)
    (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι) {C α : ℝ} (hc : 0 < C) (ha : 0 ≤ α) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : a.Potential, k.Smooth →
      ∀ K l : ℝ, 0 < K → k.RicciLower K → 0 < l → K ≤ C*l^2 →
      ∀ y : X, let S := {x | l * k.chartDistance y x < 1}
      ∀ W : X → ℝ, a.Twice W → (∀ x, 0 ≤ W x) →
        (∀ x ∈ S, -(α^2 * l^2 / 2) * W x ≤ k.laplacian W x) →
        (k.probability ν).real S * W y ≤ M * ∫ x in S, W x ∂k.probability ν := by
  let _ := conn
  let := a.realAtlas
  obtain ⟨A,_,mean⟩ := ls.at_center hn
  obtain ⟨D,hd,half⟩ := balls.half (ν := ν) conn hn hc
  let L := (4:ℝ) ^ (A * (1+Real.sqrt C))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨D * (2 * L * Real.exp α),by positivity,?_⟩
  intro k sm K l hk lower hl scale y S W reg nn sub
  let d x := l * k.chartDistance y x
  let V (p : X × ℝ) := Real.exp (α*p.2) * W p.1
  let μ := k.probability ν
  have cd : Continuous d := continuous_const.mul (k.continuous_chartDistance k.linked y)
  have dn (x) : 0 ≤ d x := mul_nonneg hl.le (Chain.distance_nonneg k.step _ _)
  have iw : IntegrableOn W S μ :=
    ((a.continuous_test reg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have curv : K ≤ 2 * (Fintype.card ι : ℝ) * C * l^2 := by
    have n : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr hn
    exact scale.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hc.le (by linarith)) (sq_nonneg _))
  have pos (p : X × ℝ) (_ : p ∈ productUnitBall d) : 0 ≤ V p :=
    mul_nonneg (Real.exp_pos _).le (nn _)
  have lap (p : X × ℝ) (hp : p ∈ productUnitBall d) : 0 ≤ k.productLaplacian l V p :=
    k.subharmonic_exp_lift reg hl p (sub _ (productUnitBall_subset d hp).1)
  have ric := k.productChartRicciLower hl lower (by positivity) curv
  have atCenter := mean k sm l C hl hc.le ric.intrinsic y V (reg.exp_lift_contMDiff α)
  have regV := reg.exp_lift α (productUnitBall d)
  have test (p : X × ℝ) (hp : p ∈ productUnitBall d) : 0 ≤ k.productHessianTrace hl V p :=
    (lap p hp).trans_eq (k.productHessianTrace_eq hl regV hp).symm
  have scaleVol := k.riemannianProbability_prod hl
  rw [← k.probability_eq_riemannian ν] at scaleVol
  have cmp := mean_bound_of_smul scaleVol (product_ball_integrable (d := d) α iw)
    (a := V (y,0)) (C := L) (fun int => atCenter int pos test)
  rw [show V (y,0) = W y by simp [V]] at cmp
  have upper := product_ball_mean cd dn ha hL.le nn iw cmp
  calc
    _ ≤ D * μ.real {x | d x < 1/2} * W y := mul_le_mul_of_nonneg_right
      (half k sm K l hk lower hl scale y) (nn _)
    _ = D * (μ.real {x | d x < 1/2} * W y) := mul_assoc _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left upper hd.le).trans_eq (mul_assoc _ _ _).symm

end Kahler.ComplexCover
