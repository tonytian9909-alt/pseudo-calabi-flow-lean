module

public import LCMA.SourceError
import Kahler.PositivePairing
import Kahler.SeriesDomination
import Mathlib.Tactic.Ring

/-! # A positive series of right hand sides in transposition

The shifted source need only be integrable. We use L² representatives
for the individual terms, without summing their L² norms. Compare
Tian–Zheng, Claim 5.21.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 μ
local notation "J" => ContinuousMap.toLp 2 μ ℝ

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) {t : ℝ} (ht : 0 < t)
local notation "R" => l2Resolvent w ν p ht
local notation "S" => b.shiftedL2 g.val ν t

include w p ht in
theorem shifted_sup_le {z : H} {C : ℝ≥0∞}
    (cap : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) → 0 ≤ S ξ →
      ENNReal.ofReal |⟪S ξ,z⟫| ≤ C * ENNReal.ofReal (∫ x, S ξ x ∂μ)) :
    eLpNorm (⇑z) ∞ μ ≤ C := by
  let P (k : H) := ∃ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) ∧ 0 ≤ k ∧ k = S ξ
  have unit : ∀ᵐ x ∂μ, J (ContinuousMap.const X (1 : ℝ)) x = 1 :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (ContinuousMap.const X (1 : ℝ))
  refine l2_sup_le_of_pairings (P := P) (one := J (ContinuousMap.const X (1 : ℝ))) ?detect unit ?_ ?_
  · exact fun y le => shiftedL2_nonneg_of_positive_image w ν p ht
      (fun ξ pos hk => le _ ⟨ξ,pos,hk,rfl⟩)
  · rintro k ⟨ξ,_,hk,_⟩
    exact hk
  · rintro k ⟨ξ,nn,hk,rfl⟩
    exact cap ξ nn hk

include w p ht in
theorem shifted_mass (ξ : a.Test) : (∫ x, S ξ x ∂μ) = ∫ x, ξ.val x ∂μ := by
  have eq := (l2Resolvent_weak w ν p ht (S ξ)).mean
  rw [l2Resolvent_shift] at eq
  exact eq.symm.trans (integral_congr_ae (b.testL2_ae ν ξ))

theorem resolvent_pairing_le (ξ : a.Test) (pos : 0 ≤ S ξ) {v : X → ℝ} (hv : MemLp v 2 μ) :
    ENNReal.ofReal (∫ x, t * (ξ.val x * v x) ∂μ) ≤
      eLpNorm (⇑(t • R (hv.toLp v))) ∞ μ * ENNReal.ofReal (∫ x, S ξ x ∂μ) := by
  refine le_trans (le_of_eq ?_) (l2_pairing_le_sup pos)
  rw [real_inner_smul_right,l2Resolvent_weak w ν p ht _ ξ,integral_const_mul]
  congr 2
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.testL2_ae ν ξ,hv.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

variable {u f : X → ℝ} {Λ A : ℝ}

/-- Positive shifts allow comparisons with a series of L² functions,
including the case where f itself is not in L². -/
theorem ChartSolution.series_error (h : ChartSolution ν g u f)
    (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ) (ha : 0 ≤ A)
    {v : ℕ → X → ℝ} (mem : ∀ j, MemLp (v j) 2 μ)
    (pos : ∀ j x, 0 ≤ v j x) (summ : ∀ x, Summable fun j => v j x)
    (size : ∀ x, |f x| ≤ A + ∑' j, v j x) :
    sourceError w ν g f t ≤ ENNReal.ofReal Λ * (ENNReal.ofReal (t*A) +
      ∑' j, eLpNorm (⇑(t • R ((mem j).toLp (v j)))) ∞ μ) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hΛ := (Real.exp_pos _).le.trans (rho x₀)
  rw [h.sourceError_eq w ν p,errorProfile_eq w ν p ht,essentialError]
  apply shifted_sup_le w ν p ht
  intro ξ nn pk
  have id : ⟪S ξ,h.data ν - R (h.data ν)⟫ =
      -(∫ x, t * (Real.exp (b.ratio g.val x) * (ξ.val x * f x)) ∂μ) := by
    rw [inner_sub_right,l2Resolvent_weak w ν p ht _ ξ,b.shiftedL2_apply,
      inner_sub_left,real_inner_smul_left,sub_right_comm,sub_self,zero_sub]
    change -(t * distributionL ν g (h.data ν) ξ) = _
    rw [(h.tested w ν).distribution w ν,← b.energy_volume w ν g,
      MovingSlice.integral_volume,integral_const_mul]
    rfl
  have ci : Integrable (fun x => t*A * ξ.val x) μ :=
    ((a.continuous_val ξ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have vi (j) : Integrable (fun x => t * (ξ.val x * v j x)) μ := by
    have mξ : MemLp ξ.val 2 μ :=
      (a.continuous_val ξ).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (mξ.integrable_mul (mem j)).const_mul t
  rw [id,abs_neg,mul_assoc,add_mul,← ENNReal.tsum_mul_right]
  refine (integral_le_series hΛ ci (fun x => mul_nonneg (mul_nonneg ht.le ha) (nn x))
    vi (fun j x => mul_nonneg ht.le (mul_nonneg (nn x) (pos j x)))
    (fun x => ((summ x).mul_left (ξ.val x)).mul_left t) ?_).trans ?_
  · intro x
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (nn x),tsum_mul_left,tsum_mul_left,mul_left_comm t]
    refine (mul_le_mul (rho x) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (size x) (nn x)) ht.le)
      (mul_nonneg ht.le (mul_nonneg (nn x) (abs_nonneg _))) hΛ).trans_eq ?_
    ring
  · apply mul_le_mul_of_nonneg_left _ zero_le
    refine add_le_add (le_of_eq ?_) (tsum_le_tsum fun j => resolvent_pairing_le w ν p ht ξ pk (mem j))
    rw [integral_const_mul,ENNReal.ofReal_mul (mul_nonneg ht.le ha),shifted_mass w ν p ht]

end LCMA
