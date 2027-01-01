module

public import Kahler.CoverResolvent
import Kahler.QuadraticAbsorption
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Green's inequality with a squared cutoff

The cross term in Tian–Zheng (4.19) can be estimated on the whole
compact cover. The cutoff need not be nonnegative. Its support enters
only in applications of the estimate.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {a : ComplexCover ι κ X} (u : a.Potential)

/-- Twice the mixed pairing with the cutoff costs half the weighted
gradient energy and twice the cutoff energy. -/
theorem cutoff_green_le [Nonempty X] (w : a.Partition) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] {g ξ : X → ℝ} (hg : a.Twice g) (hc : a.Twice ξ) :
    -(∫ x, ξ x ^ 2 * u.laplacian g x ∂u.probability ν) ≤
      ∫ x, (ξ x ^ 2 * (u.length g x)^2 / 2 + 2 * (u.length ξ x)^2) ∂u.probability ν := by
  let pair (x : X) := (u.frame u x).movingPairing (u.pull u ξ x) (u.pull u g x)
  have cont : Continuous pair := by
    have test := (u.scalar_self w ν hg).realTest (u.scalar_self w ν hc)
      (fun x => (u.smooth_pull u (by norm_num) hg x).differentiableAt (by norm_num))
      (fun _ => Eventually.of_forall fun _ => Complex.conj_ofReal _)
    exact (test.continuousMoving (u.represents_self.cutoffs w ν)).2
  have d (t : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have cξ := a.continuous_test hc
  have green : -(∫ x, ξ x ^ 2 * u.laplacian g x ∂u.probability ν) =
      ∫ x, 2 * ξ x * pair x ∂u.probability ν := by
    have eq := u.green_laplacian w ν hg hc (fun y => y ^ 2) (fun y => 2 * y)
      (fun _ => d _) (continuous_const.mul cξ)
    rw [probability, integral_smul_measure, integral_smul_measure, eq, smul_neg, neg_neg]
  rw [green]
  simp_rw [u.length_energy]
  have int {v : X → ℝ} (h : Continuous v) : Integrable v (u.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (int ((continuous_const.mul cξ).mul cont))
    (int ((((cξ.pow 2).mul (u.continuous_gradEnergy hg)).div_const 2).add
      (continuous_const.mul (u.continuous_gradEnergy hc)))) ?_
  intro x
  have gram : pair x ^ 2 ≤ u.gradEnergy ξ x * u.gradEnergy g x :=
    (u.frame u x).movingPairing_gram _ _
  refine (gram_young (2 * ξ x) zero_lt_two (u.gradEnergy_nonneg ξ x)
    (u.gradEnergy_nonneg g x) gram).trans_eq ?_
  ring

end Kahler.ComplexCover.Potential
