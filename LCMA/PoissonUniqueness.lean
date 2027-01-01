module

public import LCMA.L2Error
public import Kahler.PoissonTest
import LCMA.TestedLaplacian

/-! # Uniqueness of the unshifted distributional Poisson problem

The range of −ρ Δ on twice differentiable tests contains every centered
fourth-order test. Adding the constants suffices to detect all L²
functions in the background measure, without any regularity of the two
solutions being compared.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

theorem distributionL_unique (solve : b.PoissonTests g.val ν) {u v : H}
    (mean : (∫ x, u x ∂b.probability ν) = ∫ x, v x ∂b.probability ν)
    (eq : distributionL ν g u = distributionL ν g v) : u = v := by
  refine (a.denseRange_test4ToLp (b.probability ν) (p := 2) (by simp)).eq_of_inner_right ℝ ?_
  intro h
  let c := ∫ x, h.val x ∂b.probability ν
  let f : a.Test4 := ⟨fun x => h.val x - c, fun i => (h.property i).sub contDiffOn_const⟩
  have centered : (∫ x, f.val x ∂b.probability ν) = 0 := by
    change (∫ x, h.val x - c ∂b.probability ν) = 0
    rw [integral_sub ((a.continuous_test4 h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [c]
  obtain ⟨y,hy⟩ := solve f centered
  have split : a.test4ToLp (b.probability ν) 2 h =
      b.testL2 ν (a.constant c) - b.lcmaL2 g.val ν y := by
    apply Lp.ext
    filter_upwards [a.coeFn_test4ToLp (b.probability ν) 2 h,
      Lp.coeFn_sub (b.testL2 ν (a.constant c)) (b.lcmaL2 g.val ν y),
      b.testL2_ae ν (a.constant c), b.lcmaL2_ae g.val ν y] with x hh hs hc hl
    rw [hh, hs, Pi.sub_apply, hc, hl, sub_eq_add_neg, hy]
    exact (add_sub_cancel _ _).symm
  have constant : ⟪b.testL2 ν (a.constant c),u⟫ = ⟪b.testL2 ν (a.constant c),v⟫ := by
    change testPairing b ν u (a.constant c) = testPairing b ν v (a.constant c)
    simp only [testPairing_apply, ComplexCover.constant, integral_const_mul, mean]
  rw [split, inner_sub_left, inner_sub_left, constant]
  exact congrArg (_ - ·) (DFunLike.congr_fun eq y)

include w in
/-- The sign of the Poisson solve agrees with the source in the test dual. -/
theorem neg_distributionL_classical (y : a.Test) (h : a.Test4)
    (eq : ∀ x, -(Real.exp (b.ratio g.val x) * g.val.laplacian y.val x) = h.val x) :
    -distributionL ν g (b.testL2 ν y) =
      testPairing b ν (a.test4ToLp (b.probability ν) 2 h) :=
  (TestedLaplacian.classical w ν g y).source_dual w
    ((a.coeFn_test4ToLp (b.probability ν) 2 h).mono fun x hx => hx.trans (eq x).symm)

end LCMA
