module

public import LCMA.MixedMeasure
public import Kahler.MixedFirst
public import Kahler.ClosedForm
public import Kahler.HolomorphicAtlas
import Kahler.DominatedFunctional
import Kahler.GeometricWeight
import Kahler.PerturbedVolume
import Kahler.TraceOrder
import Mathlib.Tactic.Positivity

/-! # From top powers to mixed measures

Tian–Zheng, Corollary 1.8(i), §5.3.4. The input and output inequalities
use probability volumes, whereas the external mixed inequality uses
ordinary exterior powers. We retain a separate dimension-one argument.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Set
open scoped ENNReal Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {ψ : C(X,ℝ)} {m : Measure X} {B Λ : ℝ} {r : X → ℝ}

local notation "n" => Fintype.card ι
local notation "V" => ENNReal.ofReal b.topMass
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- The Bedford–Taylor power relative to b, divided by the top
self-intersection of b. The Hessian of ψ need not exist pointwise. -/
def UnitPower (b : a.Potential) (ψ : C(X,ℝ)) (m : Measure X) : Prop :=
  b.IsBedfordTaylor ψ ((a.wedgeMeasure b.metric univ univ) • m)

/-- Dinew, *An inequality for mixed Monge–Ampère measures*, Math. Z.
262 (2009). Use k = 1 in the compact formulation of
[Thm 5.1](https://arxiv.org/pdf/0705.0974v1#page=11).
Both relative potentials are bounded. The reference measure is the
smooth top power of b, which charges no pluripolar sets. In the local
convention ddᶜ = 2i∂∂̄ one takes half our potentials. The raw mixed
measure σ has no binomial coefficient, whereas T 1 has coefficient n.
This is an external input, restricted to the continuous/smooth pair. -/
def Dinew (b : a.Potential) : Prop :=
  letI := a.realAtlas
  BorelSpace X → Finite κ → CompactSpace X → IsManifold 𝓘(ℂ, ι → ℂ) ∞ X →
    (Form.metric b).IsKahler → 1 < n →
    ∀ g : b.SameClass, (Form.metric g.val).IsKahler →
    ∀ (ψ : C(X,ℝ)) (M : Measure X), b.PositiveCurrent ψ → IsFiniteMeasure M →
    ∀ T, b.LocalPowerRecursion ψ T → (∀ ξ : C(X,ℝ), T n b ξ = ∫ x, ξ x ∂M) →
    ∀ f h : X → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ h x) →
    Integrable f (a.wedgeMeasure b.metric univ) →
    Integrable h (a.wedgeMeasure b.metric univ) →
    weightMeasure (a.wedgeMeasure b.metric univ) f ≤ M →
    weightMeasure (a.wedgeMeasure b.metric univ) h ≤ a.wedgeMeasure g.val.metric univ →
    ∀ ξ : C(X,ℝ), 0 ≤ ξ →
      (∫ x, ξ x ∂weightMeasure (a.wedgeMeasure b.metric univ)
        (fun x => f x ^ (n:ℝ)⁻¹ * h x ^ (1 - (n:ℝ)⁻¹))) ≤ (n:ℝ)⁻¹ * T 1 g.val ξ

omit [Nonempty X] in
/-- Represent the excess above the interpolated density. The mixed
measure works for every choice of the local recursion. -/
theorem Dinew.measure (high : Dinew b) (hb : b.Smooth) (hn : 1 < n)
    (hg : g.val.Smooth) (power : b.IsBedfordTaylor ψ m)
    {f h : X → ℝ} (pf : ∀ x, 0 ≤ f x) (ph : ∀ x, 0 ≤ h x)
    (hf : Integrable f (a.wedgeMeasure b.metric univ))
    (hh : Integrable h (a.wedgeMeasure b.metric univ))
    (lower : weightMeasure (a.wedgeMeasure b.metric univ) f ≤ m)
    (upper : weightMeasure (a.wedgeMeasure b.metric univ) h ≤ a.wedgeMeasure g.val.metric univ) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧
      (∀ T, b.LocalPowerRecursion ψ T → ∀ ξ : C(X,ℝ), T 1 g.val ξ = (n:ℝ) * ∫ x, ξ x ∂σ) ∧
      weightMeasure (a.wedgeMeasure b.metric univ)
        (fun x => f x ^ (n:ℝ)⁻¹ * h x ^ (1 - (n:ℝ)⁻¹)) ≤ σ := by
  obtain ⟨T,R,top⟩ := power.recursive
  have one : (1:ℝ) < n := by exact_mod_cast hn
  have pos := zero_lt_one.trans one
  let := finite_weight_geometric (s := (n:ℝ)⁻¹)
    ⟨(inv_pos.mpr pos).le, inv_le_one_of_one_le₀ one.le⟩ hf hh pf ph
  have bound := high inferInstance inferInstance inferInstance a.complexAtlas_smooth
    (Form.locallyKahler_metric hb).isKahler hn g (Form.locallyKahler_metric hg).isKahler
    ψ m power.positive power.finite T R top f h pf ph hf hh lower upper
  obtain ⟨σ,fin,le,eq⟩ := exists_measure_above ((n:ℝ)⁻¹ • (T 1 g.val).toLinearMap) bound
  refine ⟨σ,fin,?_,le⟩
  intro U Q ξ
  obtain ⟨φ,rep⟩ := g.property
  let v : C(X,ℝ) := ⟨φ,a.continuous_test rep.twice⟩
  rw [Q.unique R hn.le (ψ := v) rep, eq]
  exact (mul_inv_cancel_left₀ pos.ne' (T 1 g.val ξ)).symm

theorem UnitPower.raw (power : UnitPower b ψ m) : b.IsBedfordTaylor ψ (V • m) := by
  rwa [← b.wedge_mass]

section Weight
omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]

private theorem scale_le {μ η : Measure X} (d : ℝ≥0∞) (le : μ ≤ η) :
    d • μ ≤ d • η :=
  Measure.le_iff'.mpr fun s => mul_le_mul_of_nonneg_left (le s) bot_le

private theorem weight_le_integrable {μ η : Measure X} [IsFiniteMeasure η] {f : X → ℝ}
    (hf : AEMeasurable f μ) (pos : ∀ x, 0 ≤ f x) (le : weightMeasure μ f ≤ η) :
    Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have fin := (le univ).trans_lt (measure_lt_top _ _)
  rw [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at fin
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using fin

private theorem weight_mul (μ : Measure X) (f : X → ℝ) (hB : 0 ≤ B) :
    weightMeasure μ (fun x => B * f x) = ENNReal.ofReal B • weightMeasure μ f := by
  rw [weightMeasure,weightMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hB]
  rfl

private theorem weight_div {μ : Measure X} {k : ℕ} (hB : 0 < B)
    (dom : weightMeasure μ (fun x => |r x| ^ k) ≤ ENNReal.ofReal (B ^ k) • m) :
    weightMeasure μ (fun x => (|r x| / B) ^ k) ≤ m := by
  have pos := pow_pos hB k
  have le := scale_le (ENNReal.ofReal (B ^ k))⁻¹ dom
  rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pos).ne'
    ENNReal.ofReal_ne_top,one_smul,← ENNReal.ofReal_inv_of_pos pos,
    ← weight_mul _ _ (inv_nonneg.mpr pos.le)] at le
  simpa only [div_eq_inv_mul,mul_pow,inv_pow] using le

private theorem zero_weight {μ : Measure X} {k : ℕ} (meas : AEMeasurable r μ)
    (dom : weightMeasure μ (fun x => |r x| ^ k) ≤ 0) : r =ᵐ[μ] 0 := by
  have z : weightMeasure μ (fun x => |r x| ^ k) univ = 0 := nonpos_iff_eq_zero.mp (dom univ)
  rw [weightMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at z
  have eq := (lintegral_eq_zero_iff' (meas.norm.pow_const k).ennreal_ofReal).mp z
  filter_upwards [eq] with x hx
  by_contra ne
  have hp : 0 < |r x| := abs_pos.mpr ne
  exact (ENNReal.ofReal_pos.mpr (pow_pos hp k)).ne' hx

end Weight

section
include w

/-- Convert the first coefficient of the weak local recursion to
the transposed equation (5.13a), including the moving L² representative. -/
theorem IsMixedMeasure.of_first {T : ℕ → a.Potential → C(X,ℝ) →L[ℝ] ℝ}
    (hn : 0 < n) (R : b.LocalPowerRecursion ψ T)
    (eq : ∀ ξ : C(X,ℝ), T 1 g.val ξ = b.topMass * ∫ x, ξ x ∂m) :
    IsMixedMeasure ν g (J ψ) m := by
  intro ξ sm _
  have reg : ξ ∈ a.Test4 := fun i => (sm i).of_le (by simp)
  let u : C(X,ℝ) := ⟨ξ,a.continuous_test4 ⟨ξ,reg⟩⟩
  obtain ⟨φ,p⟩ := g.property
  have e := R.first w ν hn (φ := ⟨φ,a.continuous_test p.twice⟩) p (ξ := u) reg
  rw [eq] at e
  refine (mul_left_cancel₀ b.topMass_pos.ne' e).trans (congrArg (_ + ·) ?_)
  apply integral_congr_ae
  have rep : ⇑(J ψ) =ᵐ[b.probability ν] ψ := ContinuousMap.coeFn_toLp _ _
  rw [p.probability_ratio w ν]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le rep] with x hx
  exact congrArg (· * g.val.laplacian ξ x) hx.symm

/-- Dimension one requires only the defining recursion of the top
power. In particular there is no mixed inequality to import. -/
theorem UnitPower.curve (power : UnitPower b ψ m) (one : n = 1)
    (ξ : X → ℝ) (sm : a.SmoothScalar ξ) (pos : ∀ x, 0 ≤ ξ x) :
    (∫ x, ξ x ∂m) = (∫ x, ξ x ∂b.probability ν) +
      ∫ x, J ψ x * b.laplacian ξ x ∂b.probability ν := by
  obtain ⟨T,R,top⟩ := power.raw.recursive
  let self : b.SameClass := ⟨b,0,b.represents_self⟩
  have test : IsMixedMeasure ν self (J ψ) m := by
    apply IsMixedMeasure.of_first w ν (T := T) (by rw [one]; exact Nat.one_pos) R
    intro h
    change T 1 b h = _
    rw [← one,top,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal b.topMass_pos.le]
  have tr (x : X) : Wedge.trace (b.frame b x).w = 1 := by
    rw [← b.frame_T_re,b.frame_T_self,one,Nat.cast_one]
  simpa only [self,tr,mul_one] using test ξ sm pos

/-- Specialize the raw inequality to the actual moving density.
No normalization of the smooth background is imposed. -/
theorem Dinew.normalized (high : Dinew b) (hb : b.Smooth) (hn : 1 < n)
    (hg : g.val.Smooth) (power : UnitPower b ψ m)
    {f : X → ℝ} (meas : AEMeasurable f (b.probability ν)) (pos : ∀ x, 0 ≤ f x)
    (dom : weightMeasure (b.probability ν) f ≤ m) :
    ∃ η : Measure X, IsMixedMeasure ν g (J ψ) ((ENNReal.ofReal (n:ℝ)) • η) ∧
      weightMeasure (b.probability ν)
        (fun x => f x ^ (n:ℝ)⁻¹ * Real.exp ((1 - (n:ℝ)⁻¹) * b.ratio g.val x)) ≤ η := by
  let d := fun x => Real.exp (b.ratio g.val x)
  let := power.raw.finite
  have hd : Integrable d (a.wedgeMeasure b.metric univ) := by
    rw [b.wedge_probability ν]
    exact ((b.continuous_ratio g.val).rexp.integrable_of_hasCompactSupport
      (μ := b.probability ν) (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.ofReal_ne_top
  have dens : weightMeasure (a.wedgeMeasure b.metric univ) d = a.wedgeMeasure g.val.metric univ := by
    obtain ⟨_,p⟩ := g.property
    rw [b.wedge_probability ν,g.val.wedge_probability ν,p.topMass_eq,
      p.probability_ratio w ν,weightMeasure,withDensity_smul_measure]
  have raw : weightMeasure (a.wedgeMeasure b.metric univ) f ≤ V • m := by
    rw [b.wedge_probability ν,weightMeasure,withDensity_smul_measure]
    exact scale_le _ dom
  have hi := weight_le_integrable (by rw [b.wedge_probability ν]; exact meas.smul_measure _) pos raw
  obtain ⟨T,R,_⟩ := power.raw.recursive
  obtain ⟨σ,_,eq,lower⟩ := high.measure hb hn hg power.raw pos (fun x => (Real.exp_pos _).le)
    hi hd raw dens.le
  refine ⟨V⁻¹ • σ,IsMixedMeasure.of_first w ν (T := T) (Nat.zero_lt_of_lt hn) R ?_,?_⟩
  · intro ξ
    rw [eq T R,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
      ENNReal.toReal_inv,ENNReal.toReal_ofReal b.topMass_pos.le,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ n),mul_left_comm b.topMass,
      mul_inv_cancel_left₀ b.topMass_pos.ne']
  · rw [b.wedge_probability ν,weightMeasure,withDensity_smul_measure] at lower
    have le := scale_le V⁻¹ lower
    rw [smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr b.topMass_pos).ne'
      ENNReal.ofReal_ne_top,one_smul] at le
    simpa only [weightMeasure,d,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
      mul_comm (b.ratio g.val _) (1 - (n:ℝ)⁻¹)] using le

/-- The vanishing-source case does not require positivity of a mixed
product or any comparison theorem in positive dimension. -/
theorem MixedDominates.of_zero {u : Lp ℝ 2 (b.probability ν)}
    (hz : r =ᵐ[b.probability ν] 0) : MixedDominates ν g u 0 r := by
  obtain ⟨_,p⟩ := g.property
  have he : r =ᵐ[g.val.probability ν] 0 := by
    rw [p.probability_ratio w ν]
    exact (withDensity_absolutelyContinuous _ _).ae_le hz
  refine ⟨(integrable_zero X ℝ _).congr he.symm,fun ξ _ => ?_⟩
  rw [zero_mul]
  apply le_of_eq
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  simp only [hx,Pi.zero_apply,abs_zero,mul_zero]

/-- Tian–Zheng (1.9) implies the hypothesis of Theorem 1.7. The
external theorem is invoked only for B > 0 in dimensions at least two.
For a smooth auxiliary metric one can instead use
`MixedDominates.of_auxiliary` without invoking Dinew. -/
theorem UnitPower.dominates (hb : b.Smooth) (hn : 0 < n) (g : b.SameClass)
    (hg : g.val.Smooth) (rho : ∀ x, Real.exp (b.ratio g.val x) ≤ Λ)
    (high : n ≠ 1 → Dinew b) (hr : AEMeasurable r (b.probability ν)) (hB : 0 ≤ B)
    (power : UnitPower b ψ m)
    (dom : weightMeasure (b.probability ν) (fun x => |r x| ^ n) ≤
      ENNReal.ofReal (B ^ n) • m) :
    MixedDominates ν g (J ψ) (Λ ^ (n:ℝ)⁻¹ * B / n) r := by
  rcases hB.eq_or_lt with eq | pos
  · subst B
    rw [zero_pow hn.ne',ENNReal.ofReal_zero,zero_smul] at dom
    rw [mul_zero,zero_div]
    exact MixedDominates.of_zero w ν (zero_weight hr dom)
  by_cases one : n = 1
  · simp only [one,pow_one] at dom
    rw [one,Nat.cast_one,inv_one,Real.rpow_one,div_one]
    exact MixedDominates.of_curve w ν one pos.le rho m (power.curve w ν one) hr dom
  have dim := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn.ne',one⟩
  have meas : AEMeasurable (fun x => (|r x| / B) ^ n) (b.probability ν) :=
    (hr.norm.div_const B).pow_const n
  obtain ⟨η,test,lower⟩ := (high one).normalized w ν hb dim hg power meas
    (fun _ => by positivity) (weight_div pos dom)
  apply MixedDominates.of_mixed_lower w ν pos.le rho _ hn test hr
  have le := scale_le (ENNReal.ofReal B) lower
  rw [← weight_mul _ _ pos.le] at le
  have dim' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [smul_smul,← ENNReal.ofReal_mul (div_nonneg pos.le dim'.le),div_mul_cancel₀ _ dim'.ne']
  simpa only [Real.pow_rpow_inv_natCast (div_nonneg (abs_nonneg _) pos.le) hn.ne',
    ← mul_assoc B, mul_div_cancel₀ _ pos.ne'] using le

end

end LCMA
