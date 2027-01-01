module

public import LCMA.WeakSmoothing
import Mathlib.Tactic.Ring

/-! # Power decay of essential error gives a Hölder representative

The null sets may depend on the scale. We first construct a continuous
representative, then upgrade each scale separately using full support.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- Arbitrarily small errors suffice. No convergence along the whole
family of times is required for this implication. -/
theorem continuous_of_error {α D : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0)
    (err : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ ht : 0 < t,
      essentialError w ν p ht u ≤ ENNReal.ofReal ε) :
    ∃ v : C(X, ℝ), J v = u := by
  apply continuous_of_small_essentialError w ν p
  intro ε he
  obtain ⟨t, ht, cap⟩ := err ε he
  obtain ⟨v, eq, _⟩ := l2Resolvent_smoothing w ν p ht ha smooth zero he.le cap
  exact ⟨t, ht, cap, v, eq⟩

/-- The approximation statement on one fixed representative at all scales. -/
theorem approximation_of_error {α D : ℝ} (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0)
    {A σ : ℝ} (hn : 0 ≤ A) (hs : 0 < σ)
    (err : ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
      essentialError w ν p ht u ≤ ENNReal.ofReal (A * t ^ σ)) :
    ∃ v : C(X, ℝ), J v = u ∧ ApproximationBound α σ A (D * A) v := by
  obtain ⟨v, eq⟩ := continuous_of_error w ν p ha smooth zero (by
    intro ε he
    obtain ⟨δ, pos, le⟩ := exists_pos_mul_lt he A
    have hm := lt_min pos zero_lt_one
    have h := Real.rpow_pos_of_pos hm σ⁻¹
    refine ⟨_, h, (err _ h (Real.rpow_le_one hm.le (min_le_right _ _)
      (inv_pos.mpr hs).le)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [Real.rpow_inv_rpow hm.le hs.ne']
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans le.le)
  refine ⟨v, eq, ?_⟩
  intro t ht ht₁
  have cap := err t ht ht₁
  have nn := mul_nonneg hn (Real.rpow_nonneg ht.le σ)
  obtain ⟨y, ey, sup, semi⟩ := l2Resolvent_smoothing w ν p ht ha smooth zero nn cap
  have coeff : D * (t⁻¹ * (A * t ^ σ)) = D * A * t ^ (σ - 1) := by
    rw [Real.rpow_sub_one ht.ne', div_eq_mul_inv]
    ring
  rw [coeff] at sup semi
  refine ⟨y, ?_, sup, semi⟩
  exact (essentialError_rep_iff w ν p ht eq ey nn).mp cap

/-- Corollary 1.5(c). The estimate at scale one also controls the sup norm. -/
theorem holder_of_error {α D : ℝ} (ha : 0 < α) (hd : 0 ≤ D) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂b.probability ν) = 0)
    {A σ : ℝ} (hn : 0 ≤ A) (hs : 0 < σ)
    (err : ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
      essentialError w ν p ht u ≤ ENNReal.ofReal (A * t ^ σ)) :
    ∃ v : C(X, ℝ), J v = u ∧ (∀ x, |v x| ≤ A + D * A) ∧
      HolderBound (α * σ) (2 * (A + D * A)) v := by
  obtain ⟨v, eq, app⟩ := approximation_of_error w ν p ha smooth zero hn hs err
  exact ⟨v, eq, app.bound, app.holder ha hs hn (mul_nonneg hd hn)⟩

variable {I : Type*} {d : Family I X} {s : I → b.SameClass}

/-- Corollary 1.5, (1.6a). This case does not use trace decay. -/
theorem UniformDecay.weakBounded (dec : UniformDecay d s)
    (poisson : ∀ i, SlicePoisson (s i) E Y)
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → ∀ u : H, (∫ x, u x ∂b.probability ν) = 0 →
      ∀ f, TestedLaplacian ν (s i) u f →
      ∀ K : ℝ, 0 ≤ K → (∀ᵐ x ∂(s i).val.probability ν, |f x| ≤ K) →
      ∃ v : C(X, ℝ), J v = u ∧ (∀ x, |v x| ≤ C * K) ∧
        HolderBound α (2 * (C * K)) v := by
  obtain ⟨α, D, ha, lt, hd, smooth⟩ := dec.poissonHolder w ν hp density B hB
  refine ⟨α, Real.exp B + D * Real.exp B, ha, lt, by positivity, ?_⟩
  intro i hi u zero f eq K hk size
  have rho (x : X) : Real.exp (b.ratio (s i).val x) ≤ Real.exp B := by
    rw [density]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hi x))
  have sol := holder_of_error w ν (poisson i) ha hd (smooth i hi) zero
    (mul_nonneg (Real.exp_pos B).le hk) zero_lt_one (fun _ ht _ => by
      rw [Real.rpow_one]
      exact bounded_source_error w ν (poisson i) ht eq rho size)
  simpa only [add_mul, mul_assoc, mul_one] using sol

/-- Corollary 1.5, (1.6b). All constants precede i, u, f and K. No
supremum of the trace is used. -/
theorem CoverEstimates.weakTrace (est : CoverEstimates d s)
    (poisson : ∀ i, SlicePoisson (s i) E Y)
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (s i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ α η C : ℝ, 0 < α ∧ α < 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → ∀ u : H, (∫ x, u x ∂b.probability ν) = 0 →
      ∀ f, TestedLaplacian ν (s i) u f →
      ∀ K : ℝ, 0 ≤ K → (∀ᵐ x ∂(s i).val.probability ν, |f x| ≤ K * d.trace i x) →
      ∃ v : C(X, ℝ), J v = u ∧ (∀ x, |v x| ≤ C * K) ∧
        HolderBound (α * η) (2 * (C * K)) v := by
  obtain ⟨α, D, ha, lt, hd, smooth⟩ := est.decay.poissonHolder w ν hp density B hB
  obtain ⟨η, C, he, lt', hc, cap⟩ := est.trace.error w ν poisson density trace B hB
  refine ⟨α, η, C + D * C, ha, lt, he, lt', by positivity, ?_⟩
  intro i hi u zero f eq K hk size
  have sol := holder_of_error w ν (poisson i) ha hd (smooth i hi) zero
    (mul_nonneg hc hk) he (by
      intro t ht ht₁
      rw [mul_comm C K, mul_assoc]
      exact cap i hi t ht ht₁ u f eq K hk size)
  simpa only [add_mul, mul_assoc] using sol

end LCMA
