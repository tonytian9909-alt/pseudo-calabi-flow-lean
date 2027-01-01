module

public import LCMA.PowerSource
import Kahler.LpTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two powers of t in the Lᵖ estimates

Tian–Zheng (5.21). A pure Lᵖ source keeps the entire gain 1−q/p.
The minimum with the trace exponent is only taken for the mixed bound.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

/-- The coefficient for the residual in (5.21), using an oscillation
bound O at the intermediate exponent q. -/
def ModulusConstants.residual (s : ModulusConstants) (dim : ℕ) (Λ O : ℝ) : ℝ :=
  Λ + Λ ^ (dim:ℝ)⁻¹ / dim * (s.T + O)

theorem ModulusConstants.residual_pos (s : ModulusConstants) (dim : ℕ)
    {Λ O : ℝ} (hΛ : 0 < Λ) (hO : 0 ≤ O) : 0 < s.residual dim Λ O :=
  add_pos_of_pos_of_nonneg hΛ
    (mul_nonneg (div_nonneg (Real.rpow_nonneg hΛ.le _) (Nat.cast_nonneg dim))
      (add_nonneg s.trace_nn hO))

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι
local notation "μ" => b.probability ν

namespace MixedEstimates

variable {w ν} {s : ModulusConstants} {Λ K O p q : ℝ} {u f r : X → ℝ}
  (e : MixedEstimates w ν g s Λ) (h : ChartSolution ν g u f)

include e h in
/-- Split at a = ‖r‖ₚ t^(−q/p). The potential can vary with t but its
oscillation is bounded before either the metric or r is chosen. -/
theorem lp_error (hb : b.Smooth) (hn : 0 < n) (hg : g.val.Smooth)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (high : n ≠ 1 → Dinew b)
    (hq : (n:ℝ) < q) (hqp : q < p) (power : PowerBound ν b q O)
    (hk : 0 ≤ K) (mem : MemLp r (ENNReal.ofReal p) μ)
    (size : ∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    sourceError w ν g f t ≤ ENNReal.ofReal
      (K*s.T * t ^ s.η + s.residual n Λ O * lpNorm r (ENNReal.ofReal p) μ * t ^ (1-q/p)) := by
  have pos := (Nat.cast_pos.mpr hn : (0:ℝ) < n).trans hq
  obtain ⟨ha,split,reg,cap,eq⟩ := LpTruncation.at_scale mem pos hqp ht
  obtain ⟨ψ,m,aux,⟨l,ran⟩,dom⟩ := power _ _ reg cap
  have src := MixedSource.of_power w ν hb hn hg rho high ha hk (mul_nonneg ha ht.le)
    reg.aestronglyMeasurable.aemeasurable (f := f)
    (size.mono fun x hx => by linarith only [hx,split x]) aux dom
  have osc := (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ψ).mono
    (fun x hx => show l ≤ ContinuousMap.toLp 2 μ ℝ ψ x ∧
        ContinuousMap.toLp 2 μ ℝ ψ x ≤ l + O by rw [hx]; exact ran x)
  have est := e.truncated h src osc ht ht₁
  rw [eq] at est
  refine est.trans_eq (congrArg ENNReal.ofReal ?_)
  unfold ModulusConstants.residual
  ring

end MixedEstimates

/-- Two estimates with one constant, relative to the background
probability even when the residual bound is given in moving volume. -/
structure LpEstimates (g : b.SameClass) (p γ β C : ℝ) : Prop where
  pure : ∀ {u f : X → ℝ}, ChartSolution ν g u f → MemLp f (ENNReal.ofReal p) μ →
    HolderRepresentative ν b u γ (C * lpNorm f (ENNReal.ofReal p) μ)
  mixed : ∀ {u f r : X → ℝ} {K : ℝ}, ChartSolution ν g u f → 0 ≤ K →
    MemLp r (ENNReal.ofReal p) μ →
    (∀ᵐ x ∂g.val.probability ν, |f x| ≤ K * Wedge.trace (b.frame g.val x).w + |r x|) →
      HolderRepresentative ν b u β (C * (K + lpNorm r (ENNReal.ofReal p) μ))

/-- Coefficient of the common bound for the sup norm, or half the
Hölder seminorm. O is the oscillation at exponent q/n. -/
def ModulusConstants.lpConstant (s : ModulusConstants) (dim : ℕ) (Λ O : ℝ) : ℝ :=
  (1+s.D) * max s.T (s.residual dim Λ O)

theorem ModulusConstants.lpConstant_pos (s : ModulusConstants) (dim : ℕ) {Λ O : ℝ}
    (hΛ : 0 < Λ) (hO : 0 ≤ O) : 0 < s.lpConstant dim Λ O :=
  mul_pos (add_pos_of_pos_of_nonneg zero_lt_one s.smoothing_nn)
    (lt_max_of_lt_right (s.residual_pos dim hΛ hO))

variable {w ν} {s : ModulusConstants} {Λ O p q : ℝ}

/-- (1.10) for an arbitrary intermediate q. No strict lower bound on K
or on the norm is needed when selecting the exponent. -/
theorem MixedEstimates.lp (e : MixedEstimates w ν g s Λ) (hb : b.Smooth) (hn : 0 < n)
    (hg : g.val.Smooth) (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (high : n ≠ 1 → Dinew b) (hq : (n:ℝ) < q) (hqp : q < p)
    (power : PowerBound ν b q O) :
    LpEstimates ν g p (s.α * (1 - q/p)) (min (s.α * (1 - q/p)) (s.α * s.η))
      (s.lpConstant n Λ O) := by
  have hp := ((Nat.cast_pos.mpr hn : (0:ℝ) < n).trans hq).trans hqp
  have ht := sub_pos.mpr ((div_lt_one hp).mpr hqp)
  let L := max s.T (s.residual n Λ O)
  have pos : 0 ≤ L := s.trace_nn.trans (le_max_left _ _)
  have lT : s.T ≤ L := le_max_left _ _
  have lR : s.residual n Λ O ≤ L := le_max_right _ _
  constructor
  · intro u f h mem
    rw [ModulusConstants.lpConstant, mul_assoc]
    apply (e.solution h).power _ _ ht (mul_nonneg pos lpNorm_nonneg)
    intro t t₀ t₁
    have est := e.lp_error h hb hn hg rho high hq hqp power
      (K := 0) le_rfl mem (by simp) t₀ t₁
    rw [zero_mul,zero_mul,zero_add] at est
    exact est.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lR lpNorm_nonneg) (Real.rpow_nonneg t₀.le _)))
  · intro u f r K h hk mem size
    rw [← mul_min_of_nonneg _ _ s.pos.le,ModulusConstants.lpConstant,mul_assoc]
    apply (e.solution h).power _ _ (lt_min ht s.eta_pos)
      (mul_nonneg pos (add_nonneg hk lpNorm_nonneg))
    intro t t₀ t₁
    refine (e.lp_error h hb hn hg rho high hq hqp power hk mem size t₀ t₁).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_add,add_mul,mul_comm K]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_right lT hk)
        (Real.rpow_le_rpow_of_exponent_ge t₀ t₁ (min_le_right _ _))
        (Real.rpow_nonneg t₀.le _) (mul_nonneg pos hk))
      (mul_le_mul (mul_le_mul_of_nonneg_right lR lpNorm_nonneg)
        (Real.rpow_le_rpow_of_exponent_ge t₀ t₁ (min_le_left _ _))
        (Real.rpow_nonneg t₀.le _) (mul_nonneg pos lpNorm_nonneg))

end LCMA
