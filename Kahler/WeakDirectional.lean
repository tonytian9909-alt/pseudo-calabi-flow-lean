module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Kahler.LipschitzParts
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Weak directional derivatives and their closed graph in L²

The distributional identity is stated separately from integrability.
For L² representatives both pairings are continuous, including on
domains of infinite measure, since the tests have compact support.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def HasWeakDirectionalOn (ν : Measure E) (U : Set E) (f g : E → ℝ) (v : E) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y in U, g y * ψ y ∂ν) = -(∫ y in U, f y * fderiv ℝ ψ y v ∂ν)

theorem HasWeakDirectionalOn.congr {ν : Measure E} {U : Set E}
    {f g f' g' : E → ℝ} {v : E} (h : HasWeakDirectionalOn ν U f g v)
    (hf : f =ᵐ[ν.restrict U] f') (hg : g =ᵐ[ν.restrict U] g') :
    HasWeakDirectionalOn ν U f' g' v := by
  intro ψ smooth compact sub
  refine Eq.trans ?_ ((h ψ smooth compact sub).trans ?_)
  · exact integral_congr_ae (hg.symm.mono fun _ eq => congrArg (· * _) eq)
  · exact congrArg Neg.neg (integral_congr_ae (hf.mono fun _ eq => congrArg (· * _) eq))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem continuous_pair_test {μ : Measure E} {ψ : E → ℝ} (h : MemLp ψ 2 μ) :
    Continuous (fun f : Lp ℝ 2 μ => ∫ y, f y * ψ y ∂μ) := by
  refine (innerSL ℝ (h.toLp ψ)).continuous.congr fun f => ?_
  rw [innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with y hy
  rw [Real.inner_apply, hy, mul_comm]

theorem isClosed_hasWeakDirectionalOn [OpensMeasurableSpace E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] (U : Set E) (v : E) :
    IsClosed {z : Lp ℝ 2 (ν.restrict U) × Lp ℝ 2 (ν.restrict U) |
      HasWeakDirectionalOn ν U z.1 z.2 v} := by
  simp only [HasWeakDirectionalOn, Set.ofPred_forall]
  refine isClosed_iInter fun ψ => isClosed_iInter fun smooth =>
    isClosed_iInter fun compact => isClosed_iInter fun _ => ?_
  have test : MemLp ψ 2 (ν.restrict U) :=
    smooth.continuous.memLp_of_hasCompactSupport compact
  have deriv : MemLp (fun y => fderiv ℝ ψ y v) 2 (ν.restrict U) :=
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (compact.fderiv_apply ℝ v)
  exact isClosed_eq ((continuous_pair_test test).comp continuous_snd)
    ((continuous_pair_test deriv).comp continuous_fst).neg

/-- The classical derivative gives the weak one with no assumption on
the boundary of U or on the behaviour of f away from U. -/
theorem hasWeakDirectionalOn_of_c1 [FiniteDimensional ℝ E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {U : Set E} (op : IsOpen U)
    {f : E → ℝ} (reg : ContDiffOn ℝ 1 f U) (v : E) :
    HasWeakDirectionalOn ν U f (fun y => fderiv ℝ f y v) v := by
  intro ψ smooth compact sub
  have lip : LocallyLipschitzOn U (Complex.ofRealCLM ∘ f) := by
    intro x hx
    have d := Complex.ofRealCLM.contDiff.contDiffAt.comp x (reg.contDiffAt (op.mem_nhds hx))
    obtain ⟨C, s, hs, le⟩ := d.exists_lipschitzOnWith
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, le⟩
  have support : tsupport (Complex.ofRealCLM ∘ ψ) ⊆ U := by
    refine (closure_mono ?_).trans sub
    intro x hx h
    exact hx (by simp [h])
  have parts := integral_fderiv_mul_eq ν op lip (Complex.ofRealCLM.contDiff.comp smooth)
    (compact.comp_left (map_zero Complex.ofRealCLM)) support v
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (parts.trans ?_)
  · apply setIntegral_congr_fun op.measurableSet
    intro y hy
    have d := (reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    dsimp only
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y d.hasFDerivAt).fderiv, Complex.ofReal_mul]
    rfl
  · apply congrArg Neg.neg
    apply setIntegral_congr_fun op.measurableSet
    intro y _
    have d := smooth.differentiable (by simp) y
    dsimp only
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y d.hasFDerivAt).fderiv, Complex.ofReal_mul]
    rfl

/-- Specialization to the twice differentiable Dirichlet tests. -/
theorem hasWeakDirectionalOn_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {U : Set E} (op : IsOpen U)
    {f : E → ℝ} (reg : ContDiffOn ℝ 2 f U) (v : E) :
    HasWeakDirectionalOn ν U f (fun y => fderiv ℝ f y v) v :=
  hasWeakDirectionalOn_of_c1 ν op (reg.of_le one_le_two) v

end Kahler
