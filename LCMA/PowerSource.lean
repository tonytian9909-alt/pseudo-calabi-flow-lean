module

public import LCMA.MixedPower
public import LCMA.MixedEstimates
public import Kahler.ContinuousDensitySolve
import Kahler.DominatingDensity
import Mathlib.Tactic.LinearCombination

/-! # Power domination and scale-dependent auxiliary potentials

Tian–Zheng (1.9), (5.17) and Claim 5.12. The oscillation bound for
the auxiliary equation is selected before the residual or its norm.
Only the last comparison depends on the moving metric.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν
local notation "J" => ContinuousMap.toLp 2 μ ℝ

/-- Uniform control of the oscillation for the auxiliary powers in (1.9).
The scale B can exceed the actual norm, or vanish. -/
def PowerBound (b : a.Potential) (q O : ℝ) : Prop :=
  ∀ (r : X → ℝ) (B : ℝ), MemLp r (ENNReal.ofReal q) (b.probability ν) →
    lpNorm r (ENNReal.ofReal q) (b.probability ν) ≤ B →
    ∃ (ψ : C(X,ℝ)) (m : Measure X), UnitPower b ψ m ∧
      (∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + O) ∧
      weightMeasure (b.probability ν) (fun x => |r x|^n) ≤ ENNReal.ofReal (B^n) • m

/-- §5.3.7, Step 2. The L^(q/n) ball has radius two for every r and B. -/
theorem powerBound [ConnectedSpace X] (ref : b.Kolodziej) (hb : b.Smooth)
    (hn : 0 < n) {q : ℝ} (hq : (n : ℝ) < q) :
    ∃ O : ℝ, 0 ≤ O ∧ PowerBound ν b q O := by
  have hr := (one_lt_div (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr hq
  obtain ⟨O,hO,solve⟩ := ref.normalized ν hn hb hr
  refine ⟨O,hO,fun r B mem cap => ?_⟩
  obtain ⟨F,pos,mass,reg,norm,dom⟩ := dominating_density hn hq mem cap
  obtain ⟨ψ,power,osc⟩ := solve F pos mass reg norm
  exact ⟨ψ,_,power,osc,dom⟩

variable {s : ModulusConstants} {Λ A K B O : ℝ} {u f r : X → ℝ}

include w in
/-- Corollary 1.8(i) for continuous auxiliary potentials. The
conversion factor multiplies only the coefficient B. -/
theorem MixedSource.of_power (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → Dinew b)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hr : AEMeasurable r μ) (size : ∀ᵐ x ∂g.val.probability ν,
      |f x| ≤ A + K * Wedge.trace (b.frame g.val x).w + |r x|)
    {ψ : C(X,ℝ)} {m : Measure X} (power : UnitPower b ψ m)
    (dom : weightMeasure μ (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B ^ n) • m) :
    MixedSource ν g f (J ψ) A K (Λ ^ (n:ℝ)⁻¹ / n * B) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hΛ := (Real.exp_pos _).trans_le (rho x)
  rw [div_mul_eq_mul_div]
  exact ⟨ha,hk,by positivity,r,size,power.dominates w ν hb hn g hg rho high hr hB dom⟩

variable {w ν} in
/-- (5.20) on a single scale. Only essential bounds are used, so the
potential may be discontinuous and may change with t. -/
theorem MixedEstimates.truncated (e : MixedEstimates w ν g s Λ)
    (h : ChartSolution ν g u f) {ψ : Lp ℝ 2 μ} (src : MixedSource ν g f ψ A K B)
    {l : ℝ} (ran : ∀ᵐ x ∂μ, l ≤ ψ x ∧ ψ x ≤ l + O)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    sourceError w ν g f t ≤ ENNReal.ofReal
      (Λ * (A * t) + K * s.T * t ^ s.η + B * (s.T + O)) := by
  refine (e.oscillation h src ran t ht ht₁).trans (ENNReal.ofReal_le_ofReal ?_)
  have cap := mul_le_of_le_one_right (mul_nonneg src.mixed_nn s.trace_nn)
    (Real.rpow_le_one ht.le ht₁ s.eta_pos.le)
  linear_combination cap

end LCMA
