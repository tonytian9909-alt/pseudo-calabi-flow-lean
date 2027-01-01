module

public import LCMA.TraceError
public import Kahler.ContinuousRepresentative

/-! # Essential approximation errors and continuous representatives

Only a sequence of arbitrarily small errors is needed. At the chosen
parameters the approximants must admit continuous representatives.
-/

@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "R" => l2Resolvent w ν p ht

theorem essentialError_le_iff {u : H} {A : ℝ} (hA : 0 ≤ A) :
    essentialError w ν p ht u ≤ ENNReal.ofReal A ↔
      ∀ᵐ x ∂b.probability ν, |u x - R u x| ≤ A := by
  refine ⟨fun h => ?_, essentialError_le w ν p ht⟩
  rw [essentialError, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at h
  filter_upwards [Lp.coeFn_sub u (R u),
    ae_le_eLpNormEssSup (f := ⇑(u - R u)) (μ := b.probability ν)] with x eq le
  have cap := le.trans h
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hA, eq] at cap
  exact cap

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- For continuous representatives, the same constant bounds the error
at every point, without requiring a null set common to all scales. -/
theorem essentialError_rep_iff {u : H} {v y : C(X, ℝ)} (ev : J v = u) (ey : J y = R u)
    {A : ℝ} (hn : 0 ≤ A) :
    essentialError w ν p ht u ≤ ENNReal.ofReal A ↔ ∀ x, |v x - y x| ≤ A := by
  rw [essentialError_le_iff w ν p ht hn, ← ey, ← ev]
  have av := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v
  have ay := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) y
  constructor
  · intro h
    apply abs_sub_le_of_ae (μ := b.probability ν)
    filter_upwards [h, av, ay] with x hx hv hy
    rwa [hv, hy] at hx
  · intro h
    filter_upwards [av, ay] with x hv hy
    rw [hv, hy]
    exact h x

theorem essentialError_continuous_iff (v : C(X, ℝ)) {A : ℝ} (hn : 0 ≤ A) :
    essentialError w ν p ht (J v) ≤ ENNReal.ofReal A ↔
      ∀ x, |v x - continuousResolvent w ν p ht v x| ≤ A :=
  essentialError_rep_iff w ν p ht rfl (continuousResolvent_toLp w ν p ht v).symm hn

/-- For arbitrarily accurate approximants, require a continuous representative
only at the parameters actually used. There is no monotonicity hypothesis. -/
theorem continuous_of_small_essentialError {u : H}
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ ht : 0 < t,
      essentialError w ν p ht u ≤ ENNReal.ofReal ε ∧
      ∃ v : C(X, ℝ), J v = l2Resolvent w ν p ht u) :
    ∃ v : C(X, ℝ), J v = u := by
  have approx (ε : ℝ) (he : 0 < ε) :
      ∃ v : C(X, ℝ), ∀ᵐ x ∂b.probability ν, |u x - v x| ≤ ε := by
    obtain ⟨t, ht, cap, v, eq⟩ := h ε he
    have bound := (essentialError_le_iff w ν p ht he.le).mp cap
    rw [← eq] at bound
    refine ⟨v, ?_⟩
    filter_upwards [bound, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v]
      with x hx hv
    rwa [hv] at hx
  obtain ⟨v, hv⟩ := exists_continuous_representative (b.probability ν) approx
  refine ⟨v, Lp.ext ?_⟩
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) v).trans hv.symm

end LCMA
