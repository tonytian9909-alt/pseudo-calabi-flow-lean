module

public import LCMA.LogTorus
public import LCMA.LogModulus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sharpness at a prescribed logarithmic moment

The source and the weak solution are scaled together, before choosing a
stronger exponent, a candidate bound, or a representative. The obstruction
uses the same weighted increments as the upper bound in Corollary 1.8(iv).
Changing the solution on a null set cannot remove it.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Real MeasureTheory Filter Set Topology
open scoped ContDiff

namespace LogModulus

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {v : C(X, ℝ)} {γ c : ℝ}

/-- Positive scaling preserves divergence of the weighted oscillation. -/
theorem divergence_smul (hc : 0 < c)
    (lim : Tendsto (fun r => log (exp 1 / r) ^ γ * continuousModulus v r)
      (𝓝[>] 0) atTop) :
    Tendsto (fun r => log (exp 1 / r) ^ γ * continuousModulus (c • v) r)
      (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (lim.const_mul_atTop hc)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with r hr h₁
  have inc : continuousModulus v r ≤ continuousModulus (c • v) r / c := by
    apply continuousModulus_le _ (div_nonneg (continuousModulus_nonneg _ _) hc.le)
    intro x y h
    rw [le_div_iff₀ hc,mul_comm]
    have bound := le_continuousModulus (c • v) h
    change |c * v x - c * v y| ≤ _ at bound
    rwa [← mul_sub,abs_mul,abs_of_pos hc] at bound
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hc).mp inc)
    (rpow_nonneg (weight_pos hr h₁.le).le _)

variable [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- Every representative has violating pairs at every sufficiently small
scale. A slightly smaller radius leaves room to move both points into
a dense set of full measure without assuming the new representative continuous. -/
theorem bad_pairs {A : ℝ} (hA : 0 ≤ A)
    (lim : Tendsto (fun r => log (exp 1 / r) ^ γ * continuousModulus v r)
      (𝓝[>] 0) atTop) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : X → ℝ, w =ᵐ[μ] v →
      ∃ x y, dist x y < r ∧ A < log (exp 1 / r) ^ γ * |w x - w y| := by
  let W (t : ℝ) := log (exp 1 / t) ^ γ
  obtain ⟨R,hR,large⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (lim.eventually (eventually_gt_atTop (2 * A)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR (zero_lt_one : (0:ℝ) < 1))] with r hr
  intro w hw
  obtain ⟨hrR,hr₁⟩ := lt_min_iff.mp hr.2
  have pos := weight_pos hr.1 hr₁.le
  have hp : 0 < W r := rpow_pos_of_pos pos _
  have cont : ContinuousAt W r :=
    ((continuousAt_const.div continuousAt_id hr.1.ne').log
      (div_pos (exp_pos _) hr.1).ne').rpow_const (Or.inl pos.ne')
  have low : ∀ᶠ s in 𝓝[<] r, W s < 2 * W r :=
    (cont.eventually (eventually_lt_nhds (by linarith : W r < 2 * W r))).filter_mono
      nhdsWithin_le_nhds
  have inside : ∀ᶠ s in 𝓝[<] r, s ∈ Ioo 0 r := Ioo_mem_nhdsLT hr.1
  obtain ⟨s,⟨hs,hsr⟩,small⟩ := (inside.and low).exists
  have high : 2 * A < W s * continuousModulus v s := large ⟨hs,hsr.trans hrR⟩
  have exists_pair : ∃ x y, dist x y ≤ s ∧ A < W r * |v x - v y| := by
    by_contra! no
    have upper := continuousModulus_le v (div_nonneg hA hp.le) (r := s)
      (fun x y h => (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact no x y h))
    apply high.not_ge
    refine (mul_le_mul_of_nonneg_right small.le (continuousModulus_nonneg v _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact (le_div_iff₀ hp).mp upper)
      zero_le_two
  obtain ⟨x,y,d,h⟩ := exists_pair
  let U := {z : X × X | dist z.1 z.2 < r ∧ A < W r * |v z.1 - v z.2|}
  have op : IsOpen U := by
    have left : Continuous (fun z : X × X => dist z.1 z.2) := by fun_prop
    have right : Continuous (fun z : X × X => W r * |v z.1 - v z.2|) := by fun_prop
    exact (isOpen_lt left continuous_const).inter (isOpen_lt continuous_const right)
  have dense := Measure.dense_of_ae hw
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,⟨da,dh⟩⟩ := (dense.prod dense).exists_mem_open op
    ⟨(x,y),d.trans_lt hsr,h⟩
  exact ⟨a,b,da,by rw [show w a = v a from ha,show w b = v b from hb]; exact dh⟩

/-- No continuous representative satisfies the boundedness clause of (1.11b). -/
theorem unbounded_values
    (lim : Tendsto (fun r => log (exp 1 / r) ^ γ * continuousModulus v r)
      (𝓝[>] 0) atTop) {w : C(X, ℝ)} (hw : ⇑w =ᵐ[μ] v) :
    ¬ BddAbove (values w γ) := by
  rintro ⟨A,cap⟩
  have inside : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r,⟨hr,h₁⟩,all⟩ := (inside.and
      (bad_pairs (μ := μ) (abs_nonneg A) lim)).exists
  obtain ⟨x,y,d,h⟩ := all w hw
  exact (le_abs_self A).not_gt (h.trans_le ((mul_le_mul_of_nonneg_left
    (le_continuousModulus w d.le) (rpow_nonneg (weight_pos hr h₁).le _)).trans
      ((upper_iff w).mp cap r hr h₁)))

end LogModulus

namespace LogSharpness
open LogBands SmallQuotientBall

variable {n : ℕ} {m K : ℝ}

/-- For 0 < c ≤ 1 the moment of cf is at most c times that of f.
The normalization works even when the original moment vanishes. -/
theorem contract_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hn : 0 < n) (hm : 0 ≤ m) (hK : 0 < K)
    (hf : AEMeasurable f μ) (int : Integrable (fun x => |f x| ^ n * height f x ^ m) μ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      Integrable (fun x => |c * f x| ^ n * height (fun y => c * f y) x ^ m) μ ∧
      (∫ x, |c * f x| ^ n * height (fun y => c * f y) x ^ m ∂μ) ≤ K := by
  let M := ∫ x, |f x| ^ n * height f x ^ m ∂μ
  let c := min 1 (K / (1 + |M|))
  have hc : 0 < c := lt_min one_pos (div_pos hK (by positivity))
  have small : c ≤ 1 := min_le_left _ _
  have bound : c * M ≤ K :=
    (mul_le_mul_of_nonneg_left ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
      hc.le).trans ((le_div_iff₀ (by positivity : 0 < 1 + |M|)).mp (min_le_right _ _))
  let g (x : X) := c * f x
  have me : AEMeasurable g μ := aemeasurable_const.mul hf
  have ma : AEMeasurable (fun x => |g x|) μ := by simpa [Real.norm_eq_abs] using me.norm
  have nn (x : X) : 0 ≤ height g x := zero_le_one.trans (one_le_height g x)
  have le (x : X) : |g x| ^ n * height g x ^ m ≤ c * (|f x| ^ n * height f x ^ m) := by
    have eq : |g x| = c * |f x| := by rw [show g x = c * f x from rfl,abs_mul,abs_of_pos hc]
    have log_le : height g x ≤ height f x :=
      log_le_log (by positivity) (add_le_add_right
        (eq.trans_le (mul_le_of_le_one_left (abs_nonneg _) small)) _)
    rw [eq, mul_pow, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one hc.le small hn.ne') (by positivity))
      (rpow_le_rpow (nn x) log_le hm) (rpow_nonneg (nn x) _) (by positivity)
  have hi : Integrable (fun x => |g x| ^ n * height g x ^ m) μ := by
    refine (int.const_mul c).mono'
      ((ma.pow aemeasurable_const).mul
        ((height_aemeasurable me).pow aemeasurable_const)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (nn x) m))]
    exact le x
  refine ⟨c,hc,small,hi,(integral_mono hi (int.const_mul c) le).trans ?_⟩
  rw [integral_const_mul]
  exact bound

end LogSharpness

open SmallQuotientBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : AddSubgroup E}
  [MeasurableSpace (E ⧸ Γ)] {μ : Measure (E ⧸ Γ)}

local notation "q" => QuotientAddGroup.mk' Γ

namespace SmallQuotientBall

/-- The weak equation for Δ = Δ_real / 2, with normalized solution
and prescribed directional derivatives. Tests are C¹ on the periodic lift. -/
structure PeriodicSolution (μ : Measure (E ⧸ Γ)) (u f : E ⧸ Γ → ℝ) : Prop where
  source : Integrable f μ
  compatible : (∫ x, f x ∂μ) = 0
  solution : MemLp u 2 μ
  centered : (∫ x, u x ∂μ) = 0
  derivatives : ∀ v : E, MemLp (directional u v) 2 μ ∧
    ∀ ξ : E ⧸ Γ → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
      (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ
  equation : ∀ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
    ∀ ξ : E ⧸ Γ → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
      2 * (∫ x, f x * ξ x ∂μ) +
        (∫ x, ∑ i, directional u (b i) x * directional ξ (b i) x ∂μ) = 0

theorem PeriodicSolution.scale {f u : E ⧸ Γ → ℝ} (h : PeriodicSolution μ u f) (c : ℝ) :
    PeriodicSolution μ (fun x => c * u x) (fun x => c * f x) := by
  have eq (v : E) : directional (fun x => c * u x) v = fun x => c * directional u v x :=
    funext fun _ => deriv_const_mul_field c
  refine ⟨h.source.const_mul c, by rw [integral_const_mul,h.compatible,mul_zero],
    h.solution.const_mul c,by rw [integral_const_mul,h.centered,mul_zero],?_,?_⟩
  · intro v
    rw [eq]
    refine ⟨(h.derivatives v).1.const_mul c,?_⟩
    intro ξ sm
    simp only [mul_assoc,integral_const_mul,(h.derivatives v).2 ξ sm,mul_neg]
  intro b ξ sm
  simp only [eq,mul_assoc,← Finset.mul_sum,integral_const_mul]
  rw [mul_left_comm,← mul_add,h.equation b ξ sm,mul_zero]

end SmallQuotientBall

namespace LogSharpness
open LogBands

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [IsClosed (Γ : Set E)]
  [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)] [μ.IsAddHaarMeasure]
  [DiscreteTopology Γ] [IsProbabilityMeasure μ] {n : ℕ} {m K : ℝ}

/-- On one flat quotient the critical and supercritical counterexamples
exist under every positive moment budget. In the supercritical case a
single example rules out all larger exponents, even after changes on a
null set. In the critical case even essential boundedness fails. -/
theorem prescribed_moment (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hm : (n : ℝ)-1 ≤ m) (hK : 0 < K) :
    ∃ f u : E ⧸ Γ → ℝ, PeriodicSolution μ u f ∧
      Integrable (fun x => |f x| ^ n * height f x ^ m) μ ∧
      (∫ x, |f x| ^ n * height f x ^ m ∂μ) ≤ K ∧
      (m = (n : ℝ)-1 → ¬ MemLp u ⊤ μ) ∧
      ((n : ℝ)-1 < m → Continuous u ∧ ∀ γ : ℝ, LogModulus.exponent n m < γ →
        (∀ w : C(E ⧸ Γ, ℝ), ⇑w =ᵐ[μ] u → ¬ BddAbove (LogModulus.values w γ)) ∧
        ∀ A : ℝ, 0 ≤ A → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : E ⧸ Γ → ℝ, w =ᵐ[μ] u →
          ∃ x y, dist x y < r ∧ A < log (exp 1 / r) ^ γ * |w x - w y|) := by
  obtain ⟨f,u,hi,hf,mom,_,lp,hu,du,eq,endpt,sharp⟩ :=
    proposition_5_24 (μ := μ) dim hn hm
  have sol : PeriodicSolution μ u f := ⟨hi,hf,lp,hu,du,eq⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨c,hc,_,int,cap⟩ := contract_moment (n := n) (m := m)
    (by omega) (by linarith) hK hi.aemeasurable mom
  refine ⟨_,_,sol.scale c,int,cap,?_,?_⟩
  · intro he lp'
    apply endpt he
    simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using (lp'.const_mul c⁻¹)
  intro gt
  obtain ⟨v,rfl,lim⟩ := sharp gt
  refine ⟨continuous_const.mul v.continuous,?_⟩
  intro γ hγ
  rw [LogModulus.exponent,ite_eq_right (by omega : n ≠ 1)] at hγ
  have high := LogModulus.divergence_smul hc (lim γ hγ)
  exact ⟨fun _ hw => LogModulus.unbounded_values high hw,
    fun _ hA => LogModulus.bad_pairs (μ := μ) hA high⟩

end LogSharpness
end LCMA
