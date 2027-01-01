module

public import Kahler.Heat.HeatBlockBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The late time part of the heat integral in dimension at least two -/
@[expose] public section
noncomputable section
namespace Kahler.HeatBlock
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r V : ℕ → ℝ} {u : ℝ → Lp ℝ 2 μ} {a C ε B : ℝ} {n J : ℕ} {f : X → ℝ}

/-- Coefficient after taking the critical root, prior to inserting
the cutoff scale. -/
def lateConstant (n : ℕ) (a C B : ℝ) :=
  let q := ((n:ℝ)-1)⁻¹
  ((1+q) * (C ^ q / (1-a)) * B) ^ (((n:ℝ)-1)/n)

theorem exponents (hn : 2 ≤ n) :
    let q := ((n:ℝ)-1)⁻¹
    (n:ℝ).HolderConjugate (1+q) ∧ 1+q ≤ 2 ∧ 1/(1+q) = ((n:ℝ)-1)/n := by
  intro q
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have low : 1 < (n:ℝ) := by linarith
  have eq : 1 + q = (n:ℝ) / (n-1:ℝ) := by
    have h := sub_pos.mpr low
    dsimp [q]
    field_simp
    ring
  refine ⟨(Real.holderConjugate_iff_eq_conjExponent low).mpr eq,?_,?_⟩
  · have bound : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith only [bound]
  · rw [eq,one_div,inv_div]

theorem lateConstant_nonneg (hn : 2 ≤ n) (ha : a < 1) (hc : 0 ≤ C) (hb : 0 ≤ B) :
    0 ≤ lateConstant n a C B := by
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.rpow_nonneg (mul_nonneg
    (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (by linarith)))
      (div_nonneg (Real.rpow_nonneg hc _) (sub_nonneg.mpr ha.le))) hb) _

namespace Profile
variable (p : Profile (μ := μ) r u)
include p

omit [IsProbabilityMeasure μ] in
theorem late_inner (hf : MemLp f 2 μ) (nn : ∀ x, 0 ≤ f x) (lo : r J ≤ ε) (hi : ε ≤ r 0) :
    (∫ s in ε..r 0, ⟪u s,hf.toLp f⟫) ≤ (∫ x, f x * total r u J x ∂μ) := by
  have hp : 0 ≤ hf.toLp f :=
    (Lp.coeFn_nonneg _).mp (hf.coeFn_toLp.mono fun x hx => (nn x).trans_eq hx.symm)
  have le := p.anti (Nat.zero_le J)
  have cont : ContinuousOn (fun s => ⟪u s,hf.toLp f⟫) (Icc (r J) (r 0)) :=
    (p.cont.mono (p.inside (i := 0) (j := J))).inner continuousOn_const
  have int := cont.intervalIntegrable_of_Icc le (μ := volume)
  have ae : 0 ≤ᵐ[volume.restrict (Ioc (r J) (r 0))] fun s => ⟪u s,hf.toLp f⟫ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact (l2_nonneg_iff_inner_nonneg _).mp hp _ (p.pos _ ⟨(p.radius J).trans hs.1,hs.2⟩)
  refine (intervalIntegral.integral_mono_interval lo hi le_rfl ae int).trans_eq ?_
  simp_rw [real_inner_comm (hf.toLp f) _]
  rw [← p.pairing (Nat.zero_le J),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply,hx]
  rfl

/-- (5.44) from the averaged volume and the diagonal pairing. The
time cutoff may fall inside the last block. -/
theorem late (hn : 2 ≤ n) (ha : a < 1) (hc : 0 < C) (hb : 0 ≤ B) (hv : ∀ i, 0 < V i)
    (step : ∀ j, r (j+1) ≤ a * r j) (cap : CrossBound r V u C J)
    (avg : (∑ i ∈ Finset.range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ B * J)
    (hf : MemLp f 2 μ) (mem : MemLp f n μ) (nn : ∀ x, 0 ≤ f x)
    (lo : r J ≤ ε) (hi : ε ≤ r 0) :
    (∫ s in ε..r 0, ⟪u s,hf.toLp f⟫) ≤
      lateConstant n a C B * lpNorm f n μ * (J:ℝ)^(((n:ℝ)-1)/n) := by
  let q := ((n:ℝ)-1)⁻¹
  obtain ⟨conj,small,exp⟩ := exponents hn
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have pp := add_pos one_pos hq
  have hnp : 0 < (n:ℝ) := by linarith
  let F := total r u J
  have mf : MemLp f (ENNReal.ofReal n) μ := by simpa only [ENNReal.ofReal_natCast] using mem
  have reg : MemLp (⇑F) (ENNReal.ofReal (1+q)) μ :=
    (Lp.memLp F).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal small)
  have pos := (Lp.coeFn_nonneg F).mpr (p.positive (Nat.zero_le J))
  have est := integral_mul_le_Lp_mul_Lq_of_nonneg conj (ae_of_all _ nn) pos mf reg
  have norm : (∫ x, f x ^ (n:ℝ) ∂μ) ^ (1/(n:ℝ)) = lpNorm f n μ := by
    rw [← ENNReal.ofReal_natCast,lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hnp).ne' ENNReal.ofReal_ne_top mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hnp.le,one_div]
    simp only [Real.norm_of_nonneg (nn _)]
  rw [norm,exp] at est
  refine (p.late_inner hf nn lo hi).trans (est.trans ?_)
  have integ : 0 ≤ ∫ x, F x ^ (1+q) ∂μ :=
    integral_nonneg_of_ae (pos.mono fun x hx => Real.rpow_nonneg hx _)
  have cmp := Real.rpow_le_rpow integ (p.critical hn ha hc hv step cap avg)
    (div_nonneg (by linarith : 0 ≤ (n:ℝ)-1) hnp.le)
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg pp.le (div_nonneg (Real.rpow_nonneg hc.le _)
    (sub_nonneg.mpr ha.le))) hb) (Nat.cast_nonneg _)] at cmp
  rw [mul_comm (lateConstant _ _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left cmp lpNorm_nonneg

end Profile
end Kahler.HeatBlock
