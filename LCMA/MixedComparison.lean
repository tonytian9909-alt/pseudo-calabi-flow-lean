module

public import LCMA.MixedBarrier
public import LCMA.SourceError
import Kahler.CoverLengthTrace
import Mathlib.Tactic.Ring

/-! # Mixed Monge–Ampère domination and the approximation error

Tian–Zheng Theorem 1.7. We write the mixed measure in transposition
using (5.13a), then compare in L² by (5.14b). The density bound Λ
applies to the constant summand only. No pointwise trace bound or
Sobolev regularity of the auxiliary potential is used.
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

/-- Zω, the density of the reference trace in background volume. -/
def weightedTrace (g : b.SameClass) : C(X, ℝ) :=
  ⟨_, a.continuous_test (twice_trace_source b g.val)⟩

/-- Domination by nB ωψ ∧ ω^(n−1), expressed using (5.13a).
Both the residual and the trace use moving volume. The distribution
includes the density factor in the definition of L. -/
structure MixedDominates (g : b.SameClass) (ψ : H) (B : ℝ) (r : X → ℝ) : Prop where
  integrable : Integrable r (g.val.probability ν)
  tests : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
    (∫ x, ξ.val x * |r x| ∂g.val.probability ν) ≤ B *
      ((∫ x, ξ.val x * Wedge.trace (b.frame g.val x).w ∂g.val.probability ν) +
        distributionL ν g ψ ξ)

variable {u f r : X → ℝ} {ψ : Lp ℝ 2 (b.probability ν)} {Λ a₀ K B A Z : ℝ}

include w in
theorem weightedTrace_pairing (g : b.SameClass) (ξ : a.Test) :
    testPairing b ν (J (weightedTrace g)) ξ =
      ∫ x, ξ.val x * Wedge.trace (b.frame g.val x).w ∂g.val.probability ν := by
  rw [testPairing_apply,← b.energy_volume w ν g,MovingSlice.integral_volume]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν)
    (weightedTrace g)] with x hx
  rw [hx]
  exact mul_left_comm _ _ _

include w in
/-- Insert the decomposition (1.7), including its a.e. quantifier,
before solving either shifted equation. -/
theorem ChartSolution.mixed_bound (h : ChartSolution ν g u f)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (ha : 0 ≤ a₀)
    (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ a₀ + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (mixed : MixedDominates ν g ψ B r) (ξ : a.Test) (pos : ∀ x, 0 ≤ ξ.val x) :
    |distributionL ν g (h.data ν) ξ| ≤
      testPairing b ν (J (ContinuousMap.const X (Λ * a₀)) + (K+B) • J (weightedTrace g)) ξ +
        B * distributionL ν g ψ ξ := by
  have ct := a.continuous_val ξ
  have reg {m : X → ℝ} (hm : Continuous m) : Integrable m (g.val.probability ν) :=
    hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have test {m : X → ℝ} (hm : Integrable m (g.val.probability ν)) :
      Integrable (fun x => ξ.val x * m x) (g.val.probability ν) := by
    obtain ⟨C,cap⟩ := (HasCompactSupport.of_compactSpace ξ.val).exists_bound_of_continuous ct
    exact hm.bdd_mul ct.aestronglyMeasurable (ae_of_all _ cap)
  have tr := test (reg (b.continuous_trace_frame g.val))
  have ci := (reg ct).mul_const a₀
  have ri := test mixed.integrable.abs
  have le := integral_mono_ae (test h.integrable).abs ((ci.add (tr.const_mul K)).add ri)
    (size.mono fun x hx => by
      dsimp only [Pi.add_apply]
      rw [abs_mul, abs_of_nonneg (pos x),mul_left_comm K,← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left hx (pos x))
  rw [integral_add' (ci.add (tr.const_mul K)) ri,integral_add' ci (tr.const_mul K),
    integral_const_mul] at le
  have constant : (∫ x, ξ.val x * a₀ ∂g.val.probability ν) ≤
      testPairing b ν (J (ContinuousMap.const X (Λ * a₀))) ξ := by
    rw [testPairing_apply,← b.energy_volume w ν g,MovingSlice.integral_volume]
    have ib {m : X → ℝ} (hm : Continuous m) : Integrable m (b.probability ν) :=
      hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν)
      (ContinuousMap.const X (Λ * a₀))
    rw [integral_congr_ae (e.mono fun x hx => congrArg (ξ.val x * ·) hx)]
    apply integral_mono (ib ((b.continuous_ratio g.val).rexp.mul (ct.mul continuous_const)))
      (ib (ct.mul continuous_const))
    intro x
    change Real.exp (b.ratio g.val x) * (ξ.val x * a₀) ≤ ξ.val x * (Λ * a₀)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rho x) ha) (pos x)
  rw [(h.tested w ν).distribution w ν, map_add, map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,weightedTrace_pairing w ν]
  refine (abs_integral_le_integral_abs).trans (le.trans ?_)
  refine (add_le_add (add_le_add_left constant _) (mixed.tests ξ pos)).trans_eq ?_
  ring

/-- Tian–Zheng (5.15) with independent numerical bounds on the
trace resolvent and on the error of the auxiliary potential. -/
theorem ChartSolution.mixed_error (h : ChartSolution ν g u f)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (ha : 0 ≤ a₀)
    (hk : 0 ≤ K) (hb : 0 ≤ B)
    (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ a₀ + K * Wedge.trace (b.frame g.val x).w + |r x|)
    (mixed : MixedDominates ν g ψ B r)
    (cap : ∀ x, t * continuousResolvent w ν p ht (weightedTrace g) x ≤ Z)
    (hn : 0 ≤ A) (err : essentialError w ν p ht ψ ≤ ENNReal.ofReal A) :
    sourceError w ν g f t ≤ ENNReal.ofReal (Λ * a₀ * t + (K+B) * Z + B * A) := by
  have le := mixed_barrier w ν p ht (h.mixed_bound w ν rho ha size mixed)
  rw [map_add,map_smul,l2Resolvent_const,continuousResolvent_toLp] at le
  rw [h.sourceError_eq w ν p,errorProfile_eq w ν p ht]
  apply essentialError_le w ν p ht
  let v := continuousResolvent w ν p ht (weightedTrace g)
  let c := ContinuousMap.const X (Λ * a₀)
  filter_upwards [le, (essentialError_le_iff w ν p ht hn).mp err,
    Lp.coeFn_add (J c) ((K+B) • J v), Lp.coeFn_smul (K+B) (J v),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) c,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v]
    with x bound small add smul hc hv
  apply bound.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    ((abs_sub_comm _ _).trans_le small)) hb)
  change t * (J c + (K+B) • J v) x ≤ _
  rw [add,Pi.add_apply,smul,Pi.smul_apply,smul_eq_mul,hc,hv,mul_add,mul_comm t (c x),
    mul_left_comm t]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap x) (add_nonneg hk hb))

end LCMA
