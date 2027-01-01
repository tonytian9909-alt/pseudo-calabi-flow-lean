module

public import Kahler.Heat.HeatBlockBound
public import Kahler.Heat.HeatShiftL2
public import Kahler.ShiftedL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Weighted heat evolution against a localized probability density

The background probability is fixed. The generator is the moving
complex Laplacian times its density relative to the background.
To estimate a two-time pairing, first average each finite diagonal
bound over the initial support and then pass to the Hilbert space sum.
No pointwise expansion of a heat kernel is required.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace HeatTest
variable {E X : Type*} [MeasurableSpace X] {μ : Measure X}
  {J L : E → Lp ℝ 2 μ} {k v : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {T rate s : ℝ}

/-- A weak eigenvector identity on the test domain suffices.
At both endpoints we only use continuity of the path. -/
theorem spectral_coefficient (h : HeatTest J L k T u)
    (eigen : ∀ ξ, ⟪L ξ,v⟫ = -rate * ⟪J ξ,v⟫) (hs : s ∈ Icc 0 T) :
    ⟪u s,v⟫ = Real.exp (-s * rate) * ⟪k,v⟫ := by
  let p := fun t => ⟪u t,v⟫
  have cp : ContinuousOn p (Icc 0 s) :=
    (h.cont.mono (Icc_subset_Icc_right hs.2)).inner continuousOn_const
  have d (t : ℝ) (ht : t ∈ Ioo 0 s) :
      HasDerivAt p (-rate * p t) t := by
    obtain ⟨ξ,eq,der⟩ := h.deriv t ⟨ht.1,ht.2.trans_le hs.2⟩
    apply (der.inner ℝ (hasDerivAt_const t v)).congr_deriv
    rw [inner_zero_right,zero_add,eigen,eq]
  have id := discounted_pairing (t := (-rate)⁻¹) (q := fun _ => 0) hs.1 cp
    continuousOn_const (fun t ht => by simpa only [inv_inv,sub_zero] using d t ht)
  simp only [inv_inv,neg_neg,mul_zero,intervalIntegral.integral_zero,zero_add,p,h.initial] at id
  rw [neg_mul,mul_comm s,Real.exp_neg,id,inv_mul_cancel_left₀ (Real.exp_pos _).ne']

theorem profile {r : ℕ → ℝ} (h : HeatTest J L k (r 0) u)
    (mass : (∫ x, k x ∂μ) ≤ 1) (radius : ∀ i, 0 < r i) (anti : Antitone r) :
    HeatBlock.Profile r u :=
  ⟨radius,anti,h.cont.mono Ioc_subset_Icc_self,fun s hs => h.pos s (Ioc_subset_Icc_self hs),
    fun s hs => (h.mass s (Ioc_subset_Icc_self hs)).trans_le mass⟩

theorem profile_of_density [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    [IsFiniteMeasure μ] {f : C(X,ℝ)} {r : ℕ → ℝ}
    (h : HeatTest J L (ContinuousMap.toLp 2 μ ℝ f) (r 0) u)
    (mass : (∫ x, f x ∂μ) = 1) (radius : ∀ i, 0 < r i) (anti : Antitone r) :
    HeatBlock.Profile r u := by
  apply h.profile _ radius anti
  rw [integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f),mass]

end HeatTest

namespace HeatSpectral
variable {X M : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}

private theorem integrable {g : X → ℝ} (c : Continuous g) : Integrable g μ :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem square_average_le (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (mass : (∫ x, f x ∂μ) = 1) {e : X → ℝ} (ce : Continuous e) :
    (∫ x, e x * f x ∂μ)^2 ≤ ∫ x, e x ^ 2 * f x ∂μ := by
  let a := ∫ x, e x * f x ∂μ
  have h : (∫ x, 2*a * (e x * f x) - a^2 * f x ∂μ) ≤ ∫ x, e x ^ 2 * f x ∂μ := by
    refine integral_mono (integrable (by fun_prop)) (integrable (by fun_prop)) fun x => ?_
    linarith only [mul_nonneg (sq_nonneg (e x - a)) (nn x)]
  have prod : Integrable (fun x => e x * f x) μ := integrable (ce.mul cf)
  rw [integral_sub (prod.const_mul _) ((integrable cf).const_mul _),
    integral_const_mul,integral_const_mul,mass] at h
  unfold a at h
  linarith only [h]

/-- Jensen for the squared coordinates of a finite spectral expansion.
The diagonal estimate only needs to hold where the initial datum is nonzero. -/
theorem average_le (cf : Continuous f) (nn : ∀ x, 0 ≤ f x) (mass : (∫ x, f x ∂μ) = 1)
    {e : M → X → ℝ} (ce : ∀ m, Continuous (e m)) (S : Finset M) {w : M → ℝ}
    (hw : ∀ m ∈ S, 0 ≤ w m) {A : ℝ}
    (cap : ∀ x ∈ Function.support f, ∑ m ∈ S, w m * (e m x)^2 ≤ A) :
    (∑ m ∈ S, w m * (∫ x, e m x * f x ∂μ)^2) ≤ A := by
  refine (Finset.sum_le_sum (s := S) fun m hm =>
    mul_le_mul_of_nonneg_left (square_average_le cf nn mass (ce m)) (hw m hm)).trans ?_
  have int (m : M) (_ : m ∈ S) : Integrable (fun x => w m * (e m x ^ 2 * f x)) μ :=
    (integrable (((ce m).pow 2).mul cf)).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum S int]
  refine (integral_mono (integrable_finsetSum _ int) ((integrable cf).const_mul A)
    (fun x => ?_)).trans_eq (by rw [integral_const_mul,mass,mul_one])
  simp_rw [← mul_assoc,← Finset.sum_mul]
  by_cases hx : x ∈ Function.support f
  · exact mul_le_mul_of_nonneg_right (cap x hx) (nn x)
  · simp [Function.notMem_support.mp hx]

end HeatSpectral

namespace ComplexCover.Potential
variable {ι κ X M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X}

/-- The continuous representatives are twice differentiable tests.
The rates refer to the negative weighted generator in background L². -/
structure HeatSpectrum (b g : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (M : Type*) where
  basis : HilbertBasis M ℝ (Lp ℝ 2 (b.probability ν))
  e : M → a.Test
  rate : M → ℝ
  realize : ∀ m, b.testL2 ν (e m) = basis m
  eigen : ∀ m x, b.lcmaTest g (e m) x = -(rate m) * (e m).val x

namespace HeatSpectrum
variable {b g : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {φ : X → ℝ}
  (P : b.HeatSpectrum g ν M)
local notation "μ" => b.probability ν
local notation "J₂" => ContinuousMap.toLp 2 μ ℝ

theorem memLp (m : M) : MemLp (P.e m).val 2 μ :=
  (Lp.memLp (b.testL2 ν (P.e m))).ae_eq (b.testL2_ae ν (P.e m))

theorem orthonormal [DecidableEq M] (i j : M) :
    (∫ x, (P.e i).val x * (P.e j).val x ∂μ) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp P.basis.orthonormal i j
  rw [← P.realize,← P.realize,real_inner_comm,b.testL2_apply,b.testL2_apply,
    MeasureTheory.ContinuousMap.inner_toLp] at h
  simp only [starRingEnd_apply,star_trivial] at h
  exact h

theorem eigenL2 (m : M) : b.lcmaL2 g ν (P.e m) = -P.rate m • P.basis m := by
  rw [← P.realize,b.testL2_apply]
  change J₂ (b.lcmaTest g (P.e m)) = _
  rw [← map_smul]
  exact congrArg J₂ (ContinuousMap.ext (P.eigen m))

variable (rep : b.Represents g φ) (w : a.Partition)
include rep w

/-- The signs follow from Green's formula and unit normalization. -/
theorem rate_nonneg (m : M) : 0 ≤ P.rate m := by
  have h := rep.lcmaL2_inner w ν (P.e m) (P.e m)
  rw [P.eigenL2,P.realize,real_inner_smul_left,real_inner_self_eq_norm_sq,
    P.basis.orthonormal.1 m,one_pow,mul_one,g.pairing_self w ν (P.e m).property] at h
  exact (g.dirichlet_nonneg ν _).trans_eq (neg_injective h.symm)

theorem weak_eigen (m : M) (ξ : a.Test) :
    ⟪b.lcmaL2 g ν ξ,P.basis m⟫ = -P.rate m * ⟪b.testL2 ν ξ,P.basis m⟫ := by
  rw [← real_inner_smul_right,← P.eigenL2,← P.realize,real_inner_comm (b.lcmaL2 g ν (P.e m)),
    rep.lcmaL2_inner w ν,rep.lcmaL2_inner w ν,
    g.pairing_comm w ν (P.e m).property ξ.property]

variable {u : ℝ → Lp ℝ 2 (b.probability ν)} {f : C(X,ℝ)} {T s t R A : ℝ}

theorem coefficient (test : HeatTest (b.testL2 ν) (b.lcmaL2 g ν) (J₂ f) T u)
    (m : M) (hs : s ∈ Icc 0 T) :
    ⟪u s,P.basis m⟫ = Real.exp (-s * P.rate m) * ∫ x, (P.e m).val x * f x ∂μ := by
  rw [test.spectral_coefficient (P.weak_eigen rep w m) hs,← P.realize,b.testL2_apply,
    MeasureTheory.ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial]
  rfl

/-- Pairing at times s and t only uses the diagonal at one time R ≤ s+t.
All spectral sums under the integral are finite. -/
theorem pairing_le (test : HeatTest (b.testL2 ν) (b.lcmaL2 g ν) (J₂ f) T u)
    (nn : ∀ x, 0 ≤ f x) (mass : (∫ x, f x ∂μ) = 1)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (le : R ≤ s+t)
    (cap : ∀ x ∈ Function.support ⇑f, ∀ S : Finset M,
      ∑ m ∈ S, Real.exp (-R * P.rate m) * ((P.e m).val x)^2 ≤ A) :
    ⟪u s,u t⟫ ≤ A := by
  rw [← P.basis.tsum_inner_mul_inner]
  refine (P.basis.summable_inner_mul_inner (u s) (u t)).tsum_le_of_sum_le fun S => ?_
  refine le_trans ?_ (HeatSpectral.average_le f.continuous nn mass
    (fun m => a.continuous_val (P.e m)) S (fun m _ => (Real.exp_pos (-R * P.rate m)).le)
    (fun x hx => cap x hx S))
  apply Finset.sum_le_sum
  intro m _
  rw [real_inner_comm (u t),P.coefficient rep w test m hs,P.coefficient rep w test m ht,
    mul_mul_mul_comm,← Real.exp_add,← sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Real.exp_le_exp,← add_mul,← neg_add]
  exact mul_le_mul_of_nonneg_right (neg_le_neg le) (P.rate_nonneg rep w m)

/-- Local diagonal estimates at the lower endpoints of the blocks suffice.
The profile uses the same background L² measure throughout. -/
theorem crossBound {r V : ℕ → ℝ} {C : ℝ} {J : ℕ}
    (test : HeatTest (b.testL2 ν) (b.lcmaL2 g ν) (J₂ f) (r 0) u)
    (nn : ∀ x, 0 ≤ f x) (mass : (∫ x, f x ∂μ) = 1)
    (radius : ∀ i, 0 < r i) (anti : Antitone r)
    (cap : ∀ i < J, ∀ x ∈ Function.support ⇑f, ∀ S : Finset M,
      ∑ m ∈ S, Real.exp (-r (i+1) * P.rate m) * ((P.e m).val x)^2 ≤ C / V i) :
    HeatBlock.CrossBound r V u C J := by
  intro j hj i hi s hs t ht
  have ht₀ := (radius _).le.trans ht.1
  exact P.pairing_le rep w test nn mass
    ⟨(radius _).le.trans hs.1,hs.2.trans (anti (Nat.zero_le _))⟩
    ⟨ht₀,ht.2.trans (anti (Nat.zero_le _))⟩
    (hs.1.trans (le_add_of_nonneg_right ht₀)) (cap i (hi.trans_lt hj))

end HeatSpectrum
end ComplexCover.Potential
end Kahler
