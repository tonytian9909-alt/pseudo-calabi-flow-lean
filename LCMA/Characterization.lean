module

public import LCMA.ModulusLower
public import LCMA.ModulusUpper
public import LCMA.WeakHolder
import Mathlib.Tactic.Ring

/-! # Continuity and Hölder continuity detected by essential errors

The data belong to L². Both equivalences assert existence of a representative.
The power bound is only eventual and may hold on a data-dependent interval.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open Filter Topology
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- Extension by zero on nonpositive parameters only to write a right limit. -/
def errorProfile (p : SlicePoisson g E Y) (u : H) (t : ℝ) : ℝ≥0∞ :=
  if h : 0 < t then essentialError w ν p h u else 0

theorem errorProfile_eq (u : H) :
    errorProfile w ν p u t = essentialError w ν p ht u := by simp [errorProfile, ht]

variable {α D η C : ℝ}

theorem tendsto_error_of_continuous (he : 0 < η) (hc : 0 ≤ C)
    (upper : ModulusApproximation w ν p η C) (v : C(X, ℝ)) :
    Tendsto (errorProfile w ν p (J v)) (𝓝[>] 0) (𝓝 0) := by
  have pos := half_pos he
  have lim : Tendsto (fun t : ℝ => t ^ (η / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow pos.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) (η / 2) (.inr pos.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have lm := (continuousModulus_continuousAt v).tendsto.comp lim
  have l := (ENNReal.continuous_ofReal.tendsto _).comp (lm.const_mul C)
  rw [continuousModulus_zero, mul_zero, ENNReal.ofReal_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t h small
  have ht : 0 < t := h
  rw [errorProfile_eq w ν p ht]
  exact upper.error ht hc small.le v

/-- The zero mean is used only to apply smoothing to the reverse implication. -/
theorem continuous_iff_error (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    (he : 0 < η) (hc : 0 ≤ C) (upper : ModulusApproximation w ν p η C)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0) :
    (∃ v : C(X, ℝ), J v = u) ↔ Tendsto (errorProfile w ν p u) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact tendsto_error_of_continuous w ν p he hc upper v
  intro lim
  apply continuous_of_error w ν p ha smooth zero
  intro ε hε
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, errorProfile w ν p u t < ENNReal.ofReal ε :=
    lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨t, ht, cap⟩ := (hpos.and small).exists
  exact ⟨t, ht, (errorProfile_eq w ν p ht u).ge.trans cap.le⟩

/-- One finite error controls the tail outside the interval on which
the power estimate is known. -/
theorem extend_error_power (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0)
    {A σ : ℝ} (hn : 0 ≤ A) (hs : 0 < σ)
    (err : ∀ᶠ t : ℝ in 𝓝[>] 0, errorProfile w ν p u t ≤ ENNReal.ofReal (A * t ^ σ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
      essentialError w ν p ht u ≤ ENNReal.ofReal (L * t ^ min σ 1) := by
  obtain ⟨r, hr, small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp err
  have hr : 0 < r := hr
  have hd := smooth.nonneg
  let K := 1 + D * r⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  let L := max A (2 * K * A)
  refine ⟨L, le_max_of_le_left hn, ?_⟩
  intro t ht ht₁
  have hs' : t ^ σ ≤ t ^ min σ 1 :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ (min_le_left _ _)
  have aux (s : ℝ) (hp : 0 < s) (le : s ≤ r) :
      essentialError w ν p hp u ≤ ENNReal.ofReal (A * s ^ σ) := by
    rw [← errorProfile_eq]
    exact small (show s ∈ Set.Ioc (0 : ℝ) r from ⟨hp, le⟩)
  rcases le_total t r with h|h
  · exact (aux t ht h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (le_max_left _ _) hs' (by positivity) (le_max_of_le_left hn)))
  have bd := (eLpNorm_top_le_essentialError_at w ν p hr ha smooth zero).trans
    (mul_le_mul_of_nonneg_left (aux r hr le_rfl) (zero_le : 0 ≤ ENNReal.ofReal K))
  refine (essentialError_le_two_mul w ν p ht u).trans
    ((mul_le_mul_of_nonneg_left bd (zero_le : 0 ≤ (2:ℝ≥0∞))).trans ?_)
  have scale := (Real.rpow_le_rpow hr.le h hs.le).trans hs'
  have cmp : 2 * (K * (A * r ^ σ)) ≤ L * t ^ min σ 1 := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (le_max_right _ _) scale (Real.rpow_nonneg hr.le _) (le_max_of_le_left hn)
  simpa only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hk]
    using ENNReal.ofReal_le_ofReal cmp

/-- A Hölder representative gives the error exponent γη/2. -/
theorem error_of_holder (hc : 0 ≤ C) (upper : ModulusApproximation w ν p η C)
    {v : C(X, ℝ)} {γ M : ℝ} (hg : 0 < γ) (hm : 0 ≤ M) (h : HolderBound γ M v)
    (ht₁ : t ≤ 1) :
    essentialError w ν p ht (J v) ≤ ENNReal.ofReal (C * M * t ^ (γ * η / 2)) := by
  have mod (r : ℝ) (hr : 0 < r) : continuousModulus v r ≤ M * r ^ γ :=
    continuousModulus_le v (by positivity) fun x y hxy => (h x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hg.le) hm)
  refine (upper.error ht hc ht₁ v).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show γ * η / 2 = η / 2 * γ by ring, Real.rpow_mul ht.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mod _ (Real.rpow_pos_of_pos ht _)) hc

/-- Tian–Zheng (1.5d) with the big-O statement written as its eventual
inequality in the extended nonnegative reals. -/
theorem holder_iff_error_power (ha : 0 < α) (ha₁ : α ≤ 1) (smooth : PoissonHolder ν g α D)
    (he : 0 < η) (hc : 0 ≤ C) (upper : ModulusApproximation w ν p η C)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0) :
    (∃ v : C(X, ℝ), J v = u ∧ ∃ γ M : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ M ∧ HolderBound γ M v) ↔
    ∃ σ A : ℝ, 0 < σ ∧ 0 ≤ A ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, errorProfile w ν p u t ≤ ENNReal.ofReal (A * t ^ σ) := by
  constructor
  · rintro ⟨v, rfl, γ, M, hg, _, hm, h⟩
    refine ⟨γ * η / 2, C * M, by positivity, mul_nonneg hc hm, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
        with t pos small
    have ht : 0 < t := pos
    rw [errorProfile_eq w ν p ht]
    exact error_of_holder w ν p ht hc upper hg hm h small.le
  rintro ⟨σ, A, hs, hn, err⟩
  obtain ⟨L, hl, cap⟩ := extend_error_power w ν p ha smooth zero hn hs err
  have hd := smooth.nonneg
  have hp := lt_min hs zero_lt_one
  obtain ⟨v, eq, _, semi⟩ := holder_of_error w ν p ha hd smooth zero hl hp cap
  exact ⟨v, eq, _, _, mul_pos ha hp,
    (mul_le_of_le_one_right ha.le (min_le_right _ _)).trans ha₁, by positivity, semi⟩

/-- Both sides of (1.5b) at the two different background radii. -/
def ModulusBounds (p : SlicePoisson g E Y) (α η D C : ℝ) : Prop :=
  ∀ v : C(X, ℝ), (∫ x, v x ∂b.probability ν) = 0 →
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
    ENNReal.ofReal (continuousModulus v (t ^ α⁻¹)) ≤
      ENNReal.ofReal (2 + D) * essentialError w ν p ht (J v) ∧
    essentialError w ν p ht (J v) ≤
      ENNReal.ofReal (C * continuousModulus v (t ^ (η / 2)))

/-- The two scales use the same slice solver and the same reference
probability. D and C are chosen independently of the slice and the data.
They also give (1.4a) and (1.4b) via `l2Resolvent_smoothing` and `upper`. -/
theorem CoverEstimates.moduli {I : Type*} {d : Family I X} {s : I → b.SameClass}
    (est : CoverEstimates d s) (poisson : ∀ i, SlicePoisson (s i) E Y)
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (base : b.BackgroundDistance)
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (s i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ α η D C : ℝ, 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ D ∧ 0 < C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) →
      PoissonHolder ν (s i) α D ∧ ModulusApproximation w ν (poisson i) η C ∧
      ModulusBounds w ν (poisson i) α η D C := by
  obtain ⟨α, D, ha, lt, hd, smooth⟩ := est.decay.poissonHolder w ν hp density B hB
  obtain ⟨η, C, he, small, hc, upper⟩ := est.trace.modulus w ν poisson base density trace B hB
  refine ⟨α, η, D, C, ha, lt, he, small, hd, hc, fun i hi =>
    ⟨smooth i hi, upper i hi, fun v zero _ ht ht₁ => ?_⟩⟩
  exact ⟨modulus_le_error w ν (poisson i) ht ha (smooth i hi) v zero,
    (upper i hi).error ht hc.le ht₁ v⟩

end LCMA
