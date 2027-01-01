module

public import Kahler.Sobolev.SobolevFourth
public import Kahler.RegularizedLength
public import Kahler.Sobolev.SurfaceEstimate
import Mathlib.Tactic.Linarith

/-! # Fourth moments of a function and its complex gradient

Normalize before regularizing. The added one costs exactly one unit of
probability mass. No small parameter or lower bound for the gradient is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {f : M → ℝ}

include w in
theorem regularizedLength_budget (hf : a.Twice f) :
    b.dirichlet ν (b.regularizedLength f) +
      (∫ x, b.regularizedLength f x ^ 2 ∂b.probability ν) ≤
    1 + (b.dirichlet ν f + ∫ x, b.normalHessianSq f x ∂b.probability ν) := by
  have d := b.regularizedLength_c1 hf
  obtain ⟨_,ha,ric⟩ := b.ricci_size_bound
  have hh := (b.integral_normalHessianSq_le w ν ha ric hf).1
  have grad : b.dirichlet ν (b.regularizedLength f) ≤
      ∫ x, b.normalHessianSq f x ∂b.probability ν := by
    unfold dirichlet
    simp_rw [← b.length_energy]
    exact integral_mono (((b.continuous_length d).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hh (b.regularizedLength_energy hf)
  have cf := b.continuous_length (f := f) fun i => (hf i).of_le (by decide)
  have mass : (∫ x, b.regularizedLength f x ^ 2 ∂b.probability ν) =
      1 + b.dirichlet ν f := by
    simp_rw [b.regularizedLength_sq]
    have l2 : Integrable (fun x => b.length f x ^ 2) (b.probability ν) :=
      (cf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const _) l2]
    simp [b.length_energy,dirichlet]
  rw [mass]
  linarith only [grad]

theorem unit_fourth {C : ℝ} (hc : 0 ≤ C)
    (s : (b.energyFamily w ν b.origin).Sobolev 2 C)
    (hf : a.Twice f) (unit : b.sobolevW22 ν f ≤ 1) :
    (∫ x, |f x| ^ (4 : ℕ) ∂b.probability ν) ≤ (C * 2)^2 ∧
    (∫ x, b.length f x ^ (4 : ℕ) ∂b.probability ν) ≤ (C * 2)^2 := by
  obtain ⟨low,high⟩ := b.w22_first_terms ν unit
  have df (i : κ) : ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source := (hf i).of_le (by decide)
  refine ⟨b.origin_fourth w ν hc s (a.continuous_test hf) df (low.trans one_le_two),?_⟩
  have cl := b.continuous_length df
  have cr : Continuous (b.regularizedLength f) := (continuous_const.add (cl.pow 2)).sqrt
  refine le_trans ?_ (b.origin_fourth w ν hc s cr (b.regularizedLength_c1 hf)
    ((b.regularizedLength_budget w ν hf).trans (by linarith only [high])))
  exact integral_mono ((cl.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cr.abs.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => pow_le_pow_left₀ (b.length_nonneg f x)
      ((b.length_le_regularizedLength f x).trans (le_abs_self _)) 4)

end Kahler.ComplexCover.Potential
