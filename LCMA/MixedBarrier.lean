module

public import LCMA.WeakComparison
public import LCMA.ErrorCriterion
import Mathlib.Tactic.LinearCombination

/-! # Resolvent barriers for a distributional Laplacian

Tian–Zheng (5.13b)–(5.14b). Domination on nonnegative tests by
F + B Lψ gives the barrier t RₜF + B (Rₜψ − ψ). Neither the sign of B
nor continuity of ψ is needed to compare the two distributions.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht

/-- The correction has sign Rₜψ − ψ when the mixed source contains +Lψ. -/
theorem mixed_barrier_eq (F ψ : H) (B : ℝ) (ξ : a.Test) :
    let v := t • R F + B • (R ψ - ψ)
    t⁻¹ * testPairing b ν v ξ - distributionL ν g v ξ =
      testPairing b ν F ξ + B * distributionL ν g ψ ξ := by
  intro v
  have src := DFunLike.congr_fun (weakApprox_iff_dual.mp (l2Resolvent_weak w ν p ht F)) ξ
  have err := DFunLike.congr_fun
    ((l2Resolvent_error_iff w ν p ht ψ (ψ - R ψ)).mpr rfl) ξ
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul, map_sub] at src err
  dsimp only [v]
  simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  rw [mul_add,inv_mul_cancel_left₀ ht.ne',← src]
  linear_combination -B * err

/-- A distributional comparison with no elliptic regularity requirement
on the mixed potential. The null set may depend on t. -/
theorem mixed_barrier {u F ψ : H} {B : ℝ}
    (dom : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
      |distributionL ν g u ξ| ≤ testPairing b ν F ξ + B * distributionL ν g ψ ξ) :
    ∀ᵐ x ∂b.probability ν,
      |u x - R u x| ≤ t * R F x + B * (R ψ x - ψ x) := by
  let v := t • R F + B • (R ψ - ψ)
  let z := u - R u
  have source (ξ : a.Test) :
      t⁻¹ * testPairing b ν z ξ - distributionL ν g z ξ = -distributionL ν g u ξ :=
    DFunLike.congr_fun ((l2Resolvent_error_iff w ν p ht u z).mpr rfl) ξ
  have hi : z ≤ v := by
    apply shiftedDual_le w ν p ht
    intro ξ pos
    rw [source,mixed_barrier_eq w ν p ht F ψ B ξ]
    exact (neg_le_abs _).trans (dom ξ pos)
  have lo : -z ≤ v := by
    apply shiftedDual_le w ν p ht
    intro ξ pos
    rw [map_neg,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,mul_neg,neg_sub_neg,← neg_sub,
      source,neg_neg,mixed_barrier_eq w ν p ht F ψ B ξ]
    exact (le_abs_self _).trans (dom ξ pos)
  filter_upwards [(Lp.coeFn_le _ _).mpr hi, (Lp.coeFn_le _ _).mpr lo, Lp.coeFn_neg z,
    Lp.coeFn_sub u (R u), Lp.coeFn_add (t • R F) (B • (R ψ - ψ)),
    Lp.coeFn_smul t (R F), Lp.coeFn_smul B (R ψ - ψ), Lp.coeFn_sub (R ψ) ψ]
    with x upper lower nz sub add tf bψ diff
  have h : |z x| ≤ v x := abs_le.mpr
    ⟨(neg_le_neg (nz.symm.trans_le lower)).trans_eq (neg_neg _),upper⟩
  simpa only [z,v,sub,add,tf,bψ,diff,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] using h

theorem essentialError_le_oscillation {ψ : H} {l r : ℝ}
    (range : ∀ᵐ x ∂b.probability ν, l ≤ ψ x ∧ ψ x ≤ r) :
    essentialError w ν p ht ψ ≤ ENNReal.ofReal (r - l) := by
  have rep (c : ℝ) : ∀ᵐ x ∂b.probability ν, J (ContinuousMap.const X c) x = c :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) (ContinuousMap.const X c)
  have low : J (ContinuousMap.const X l) ≤ ψ :=
    (Lp.coeFn_le _ _).mp ((range.and (rep l)).mono fun _ h => h.2.trans_le h.1.1)
  have high : ψ ≤ J (ContinuousMap.const X r) :=
    (Lp.coeFn_le _ _).mp ((range.and (rep r)).mono fun _ h => h.1.2.trans_eq h.2.symm)
  have lo := l2Resolvent_mono w ν p ht low
  have hi := l2Resolvent_mono w ν p ht high
  rw [l2Resolvent_const] at lo hi
  apply essentialError_le w ν p ht
  filter_upwards [range,rep l,rep r,(Lp.coeFn_le _ _).mpr lo,(Lp.coeFn_le _ _).mpr hi]
    with x ran el er lower upper
  rw [el] at lower
  rw [er] at upper
  exact abs_sub_le_iff.mpr ⟨sub_le_sub ran.2 lower,sub_le_sub upper ran.1⟩

end LCMA
