module

public import LCMA.ResolventPair
public import LCMA.ResolventPowers
public import Kahler.DiscreteBlockMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Positive blocks of the weighted LCMA resolvent

The local input is pointwise only on the support of the initial test.
The later block is expanded into nonnegative unit-mass tests. Moving
the earlier power onto these tests uses symmetry in the background
probability and costs no extra factor involving the scale ratio.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Finset
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y)

local notation "μ" => b.probability ν

theorem continuousResolvent_pow_pairing {t : ℝ} (ht : 0 < t) (m : ℕ) (f u : C(X,ℝ)) :
    (∫ x, u x * (continuousResolvent w ν p ht ^ m) f x ∂μ) =
      ∫ x, (continuousResolvent w ν p ht ^ m) u x * f x ∂μ := by
  let J : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let R := l2Resolvent w ν p ht
  have e : ⟪(R ^ m) (J f),J u⟫ = ⟪J f,(R ^ m) (J u)⟫ :=
    ((l2Resolvent_selfAdjoint w ν p ht).pow m).isSymmetric (J f) (J u)
  simpa only [R,J,continuousResolvent_pow_toLp,MeasureTheory.ContinuousMap.inner_toLp,
    conj_trivial] using e

namespace ResolventBlocks

def massFactor (m : ℕ) (α : ℝ) : ℝ := m * (1-α)
def pointFactor (m : ℕ) (α K : ℝ) : ℝ := massFactor m α * (α⁻¹)^m * K

variable {r V : ℕ → ℝ} (hr : ∀ i, 0 < r i) (m : ℕ) (f : C(X,ℝ))

local notation "T" => fun i : ℕ => continuousResolvent w ν p (hr i)

def block (i : ℕ) : C(X,ℝ) :=
  resolventSum ((T) i) (r i) m f - resolventSum ((T) (i+1)) (r (i+1)) m f

def total (J : ℕ) : C(X,ℝ) := ∑ i ∈ range J, block w ν p hr m f i

/-- The only pointwise input, restricted to the fixed initial support.
The density u itself may have support anywhere on the manifold. -/
def OnSupport (V : ℕ → ℝ) (K : ℝ) (J : ℕ) : Prop :=
  ∀ i < J, ∀ u : C(X,ℝ), a.Twice u → 0 ≤ u → (∫ x, u x ∂μ) = 1 →
    ∀ x ∈ Function.support f, ((T) i ^ (m+1)) u x ≤ K / V i

theorem total_eq (J : ℕ) :
    total w ν p hr m f J = resolventSum ((T) 0) (r 0) m f - resolventSum ((T) J) (r J) m f := by
  unfold total block
  exact sum_range_sub' (fun i => resolventSum ((T) i) (r i) m f) J

private def term (j k : ℕ) : C(X,ℝ) :=
  ((T) j ^ (k+1)) (((T) (j+1) ^ (m-k)) f)

variable {m f} {α K q B : ℝ} {J n : ℕ}

private theorem ordered (X : Type*) [TopologicalSpace X] : IsOrderedAddMonoid C(X,ℝ) where
  add_le_add_left _ _ h _ x := add_le_add_left (h x) _

include hr in
private theorem dec (ha : α < 1) (step : ∀ i, r (i+1) = α * r i) (i : ℕ) :
    r (i+1) ≤ r i := (step i).trans_le (mul_le_of_le_one_left (hr i).le ha.le)

private theorem expand (ha : α < 1) (step : ∀ i, r (i+1) = α * r i) (j : ℕ) :
    block w ν p hr m f j =
      (r j - r (j+1)) • ∑ k ∈ range m, term w ν p hr m f j k :=
  (continuousResolvent_pair w ν p (hr j) (hr (j+1)) (dec hr ha step j)).sum_sub m f

theorem nonneg (ha : α < 1) (step : ∀ i, r (i+1) = α * r i) (hf : 0 ≤ f) (j : ℕ) :
    0 ≤ block w ν p hr m f j := by
  let := ordered X
  exact (continuousResolvent_pair w ν p (hr j) (hr (j+1)) (dec hr ha step j)).sum_sub_nonneg m hf

theorem total_nonneg (ha : α < 1) (step : ∀ i, r (i+1) = α * r i) (hf : 0 ≤ f) (J : ℕ) :
    0 ≤ total w ν p hr m f J := by
  let := ordered X
  exact sum_nonneg fun i _ => nonneg w ν p hr ha step hf i

private theorem term_mass (mass : (∫ x, f x ∂μ) = 1) (j k : ℕ) :
    (∫ x, term w ν p hr m f j k x ∂μ) = 1 := by
  rw [term,continuousResolvent_pow_mass,continuousResolvent_pow_mass,mass]

theorem mass (ha : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (unit : (∫ x, f x ∂μ) = 1) (j : ℕ) :
    (∫ x, block w ν p hr m f j x ∂μ) = massFactor m α * r j := by
  simp_rw [expand w ν p hr ha step, smul_apply,smul_eq_mul,DiscreteBlock.eval_sum]
  rw [integral_const_mul,integral_finsetSum (range m)
    (f := fun k x => term w ν p hr m f j k x)
    (fun k _ => (term w ν p hr m f j k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp_rw [term_mass w ν p hr unit, sum_const, card_range, nsmul_eq_mul,step j,massFactor]
  ring

private theorem test_le (ha : 0 < α) (ha₁ : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (hf : 0 ≤ f) (unit : (∫ x, f x ∂μ) = 1) (cap : OnSupport w ν p hr m f V K J)
    {i : ℕ} (hi : i < J) (u : C(X,ℝ)) (reg : a.Twice u) (hu : 0 ≤ u)
    (mass : (∫ x, u x ∂μ) = 1) :
    (∫ x, u x * block w ν p hr m f i x ∂μ) ≤ pointFactor m α K * r i / V i := by
  let := ordered X
  have lt := dec hr ha₁ step i
  have rati : r i / r (i+1) = α⁻¹ := by rw [step i]; have := hr i; field_simp
  let c := (r i - r (i+1)) * ((m:ℝ)*(α⁻¹)^m)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr lt) (by positivity)
  let P := ((T) i ^ (m+1))
  have bd : block w ν p hr m f i ≤ c • P f := by
    have bnd := (continuousResolvent_pair w ν p (hr i) (hr (i+1)) lt).sum_sub_le m hf
    rw [rati, ← mul_smul] at bnd
    exact bnd
  have avg : (∫ x, P u x * f x ∂μ) ≤ K / V i := by
    have int (v : C(X,ℝ)) : Integrable (fun x => v x * f x) μ :=
      (v.continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (integral_mono (int (P u)) (int (ContinuousMap.const X (K / V i))) ?_).trans_eq ?_
    · intro x
      by_cases h : f x = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_right (cap i hi u reg hu mass x h) (hf x)
    · simp only [ContinuousMap.const_apply,integral_const_mul,unit,mul_one]
  have int (v : C(X,ℝ)) : Integrable (fun x => u x * v x) μ :=
    (u.continuous.mul v.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono (int _) (int (c • P f))
    (fun x => mul_le_mul_of_nonneg_left (bd x) (hu x))).trans ?_
  simp_rw [smul_apply,smul_eq_mul,mul_left_comm (u _) c]
  rw [integral_const_mul,show (∫ x, u x * P f x ∂μ) = ∫ x, P u x * f x ∂μ from
    continuousResolvent_pow_pairing w ν p (hr i) (m+1) f u]
  refine (mul_le_mul_of_nonneg_left avg hc).trans_eq ?_
  unfold c pointFactor massFactor
  rw [step i]
  ring

/-- The i-th volume is the only one involved in estimating the pairing.
The two indices need not be ordered. -/
theorem pair (ha : 0 < α) (ha₁ : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (reg : a.Twice f) (hf : 0 ≤ f) (unit : (∫ x, f x ∂μ) = 1)
    (cap : OnSupport w ν p hr m f V K J) {i : ℕ} (hi : i < J) (j : ℕ) :
    (∫ x, block w ν p hr m f j x * block w ν p hr m f i x ∂μ) ≤
      massFactor m α * r j * (pointFactor m α K * r i / V i) := by
  let u := term w ν p hr m f j
  let z := block w ν p hr m f i
  have bd (k : ℕ) : (∫ x, u k x * z x ∂μ) ≤ pointFactor m α K * r i / V i :=
    test_le w ν p hr ha ha₁ step hf unit cap hi (u k)
      (continuousResolvent_pow_twice w ν p (hr j)
        (continuousResolvent_pow_twice w ν p (hr (j+1)) reg _) _)
      (continuousResolvent_pow_nonneg w ν p (hr j)
        (continuousResolvent_pow_nonneg w ν p (hr (j+1)) hf _) _)
      (term_mass w ν p hr unit j k)
  have eq (x : X) : block w ν p hr m f j x * z x =
      (r j - r (j+1)) * ∑ k ∈ range m, u k x * z x := by
    rw [expand w ν p hr ha₁ step,smul_apply,smul_eq_mul,DiscreteBlock.eval_sum,
      mul_assoc,sum_mul]
  change (∫ x, block w ν p hr m f j x * z x ∂μ) ≤ _
  simp_rw [eq]
  rw [integral_const_mul, integral_finsetSum (range m) (f := fun k x => u k x * z x)
    (fun k _ => ((u k).continuous.mul z.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => bd k))
    (sub_nonneg.mpr (dec hr ha₁ step j))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,step j,massFactor]
  ring

theorem massFactor_pos (hm : 0 < m) (ha₁ : α < 1) : 0 < massFactor m α :=
  mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr ha₁)

theorem pointFactor_pos (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (hk : 0 < K) :
    0 < pointFactor m α K :=
  mul_pos (mul_pos (massFactor_pos hm ha₁) (pow_pos (inv_pos.mpr ha) m)) hk

theorem moment_le (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (hq : 0 < q) (hi : q ≤ 1) (hv : ∀ i, 0 < V i) (hk : 0 < K)
    (reg : a.Twice f) (hf : 0 ≤ f) (unit : (∫ x, f x ∂μ) = 1)
    (cap : OnSupport w ν p hr m f V K J) :
    (∫ x, total w ν p hr m f J x ^ (1+q) ∂μ) ≤
      (1+q) * massFactor m α * ∑ j ∈ range J,
        r j * (∑ i ∈ range (j+1), pointFactor m α K * r i / V i) ^ q :=
  DiscreteBlock.moment_le hq hi hr hv (pointFactor_pos hm ha ha₁ hk)
    (fun j _ => nonneg w ν p hr ha₁ step hf j)
    (fun j _ => (mass w ν p hr ha₁ step unit j).le)
    (fun j hj _ hij => pair w ν p hr ha ha₁ step reg hf unit cap (hij.trans_lt hj) j)

theorem critical (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (hn : 2 ≤ n) (hv : ∀ i, 0 < V i) (hk : 0 < K)
    (reg : a.Twice f) (hf : 0 ≤ f) (unit : (∫ x, f x ∂μ) = 1)
    (cap : OnSupport w ν p hr m f V K J)
    (avg : (∑ i ∈ range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ B * J) :
    let q := ((n:ℝ)-1)⁻¹
    (∫ x, total w ν p hr m f J x ^ (1+q) ∂μ) ≤
      ((1+q) * massFactor m α * ((pointFactor m α K)^q / (1-α)) * B) * J :=
  DiscreteBlock.critical hn ha₁ hr hv (fun i => (step i).le)
    (pointFactor_pos hm ha ha₁ hk) (massFactor_pos hm ha₁).le
    (fun j _ => nonneg w ν p hr ha₁ step hf j)
    (fun j _ => (mass w ν p hr ha₁ step unit j).le)
    (fun j hj _ hij => pair w ν p hr ha ha₁ step reg hf unit cap (hij.trans_lt hj) j) avg

/-- The mass coefficient D is absorbed into the averaged volume constant
only after the discrete moment estimate. -/
def lateConstant (n m : ℕ) (α K B : ℝ) :=
  HeatBlock.lateConstant n α (pointFactor m α K) (massFactor m α * B)

theorem lateConstant_nonneg (hn : 2 ≤ n) (hm : 0 < m) (ha : 0 < α)
    (ha₁ : α < 1) (hk : 0 < K) (hb : 0 ≤ B) : 0 ≤ lateConstant n m α K B :=
  HeatBlock.lateConstant_nonneg hn ha₁ (pointFactor_pos hm ha ha₁ hk).le
    (mul_nonneg (massFactor_pos hm ha₁).le hb)

/-- The late part of the shifted inverse paired against arbitrary Lⁿ data.
Only the initial density f must be nonnegative. -/
theorem late (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (step : ∀ i, r (i+1) = α * r i)
    (hn : 2 ≤ n) (hv : ∀ i, 0 < V i) (hk : 0 < K) (hb : 0 ≤ B)
    (reg : a.Twice f) (hf : 0 ≤ f) (unit : (∫ x, f x ∂μ) = 1)
    (cap : OnSupport w ν p hr m f V K J)
    (avg : (∑ i ∈ range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ B * J)
    {h : X → ℝ} (mem : MemLp h n μ) :
    |∫ x, h x * total w ν p hr m f J x ∂μ| ≤
      lateConstant n m α K B * lpNorm h n μ * (J:ℝ)^(((n:ℝ)-1)/n) := by
  let q := ((n:ℝ)-1)⁻¹
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have d := massFactor_pos hm ha₁
  have c := pointFactor_pos hm ha ha₁ hk
  have nn : 0 ≤ (1+q) * massFactor m α * (pointFactor m α K ^ q / (1-α)) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_pos one_pos hq).le d.le)
      (div_nonneg (Real.rpow_nonneg c.le _) (sub_nonneg.mpr ha₁.le))) hb
  have estimate := critical w ν p hr hm ha ha₁ step hn hv hk reg hf unit cap avg
  refine (DiscreteBlock.pairing_of_moment hn
    (total_nonneg w ν p hr ha₁ step hf J) nn estimate mem).trans_eq ?_
  unfold lateConstant HeatBlock.lateConstant
  dsimp only [q]
  rw [mul_right_comm _ (massFactor m α) (_ / _),mul_assoc _ (massFactor m α) B]

end ResolventBlocks
end LCMA
