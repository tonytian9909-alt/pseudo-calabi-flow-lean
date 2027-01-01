module

public import Kahler.ComplexFiberEnergy
public import Kahler.FiberChartLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform level for fiber energy in a chart

The same threshold works for all cutoffs of height at least A on
seven eighths of an inner set. Only the ratio of the outer and inner
volumes enters the choice of threshold.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set MeasureTheory Metric
open scoped ContDiff

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : Y × ℂ → ℝ} {n : ℕ} {τ : ℝ}

/-- The positive levels are compact and lie over the actual support. -/
theorem complexFiberEnergy_properties (reg : ContDiff ℝ ∞ f) (comp : HasCompactSupport f)
    (nn : ∀ p, 0 ≤ f p) (n : ℕ) (ht : 0 < τ) :
    ContDiff ℝ ∞ (complexFiberEnergy f n) ∧
    (∀ y, 0 ≤ complexFiberEnergy f n y) ∧
    tsupport (complexFiberEnergy f n) ⊆ Prod.fst '' tsupport f ∧
    IsCompact {y | τ ≤ complexFiberEnergy f n y} := by
  have eq : complexFiberEnergy f n = fun y => fiberEnergy f n y / 4 := by
    funext y
    rw [fiberEnergy_eq_four,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  have sm : ContDiff ℝ ∞ (complexFiberEnergy f n) := eq.symm ▸
    (contDiff_fiberEnergy reg comp n).div_const 4
  have sub : tsupport (complexFiberEnergy f n) ⊆ Prod.fst '' tsupport f := by
    refine Subset.trans (closure_mono ?_) (tsupport_fiberEnergy_subset comp n)
    intro y hy
    change fiberEnergy f n y ≠ 0
    rw [fiberEnergy_eq_four]
    exact mul_ne_zero (by norm_num) hy
  refine ⟨sm,fun y => ?_,sub,?_⟩
  · rw [eq]
    exact div_nonneg (fiberEnergy_nonneg nn n y) (by norm_num)
  · refine (comp.image continuous_fst).of_isClosed_subset (isClosed_le continuous_const sm.continuous) ?_
    exact fun _ hy => sub (subset_tsupport _ (ht.trans_le hy).ne')

end

namespace ComplexCover
variable {m : ℕ} {κ X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype κ] [CompactSpace X] [Nonempty X] {a : ComplexCover (Fin (m+1)) κ X}
local notation "W" => (Fin (m+1) → ℂ)
local notation "ν₀" => (MeasureTheory.volume : Measure W)

/-- First inequality of Tian–Zheng (5.28). The real energy in the planar
Sobolev estimate is four times the complex energy in this statement. -/
theorem Potential.projected_high (b : a.Potential) (n : ℕ) (hn : 2 ≤ n)
    {c A Q : ℝ} (hc : 0 < c) (ha : 0 < A) (hq : 0 < Q) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {i : κ} {z : W} {s : ℝ} {D B : Set X} {χ : X → ℝ},
      ball z s ⊆ (a.e i).source →
      (∀ y ∈ ball z s, 1 ≤ c * b.density i y ∧ b.density i y ≤ c) →
      IsOpen D → D ⊆ a.e i '' ball z s →
      a.SmoothScalar χ → (∀ x, 0 ≤ χ x) → tsupport χ ⊆ D →
      B ⊆ D → (b.probability ν₀).real D ≤ Q * (b.probability ν₀).real B →
      7/8 * (b.probability ν₀).real B ≤ (b.probability ν₀).real (B ∩ {x | A ≤ χ x}) →
      3/4 * (b.probability ν₀).real B ≤ (b.probability ν₀).real
        (B ∩ {x | τ < complexFiberEnergy (a.planeTest i χ) n (a.planeProjection i x)}) := by
  let μ := b.probability ν₀
  obtain ⟨L,hl,loss⟩ := b.fiber_chart_loss n hn hc ha
  let τ : ℝ := 1 / (32 * L * Q)
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨τ,ht,?_⟩
  intro i z s D B χ src bounds op inc sm nn supp sub ratio high
  let f := a.planeTest i χ
  let π := a.planeProjection i
  let small := (D ∩ {x | fiberEnergy f n (π x) ≤ 4*τ}) ∩ {x | A ≤ χ x}
  let large := B ∩ {x | τ < complexFiberEnergy f n (π x)}
  have cover : B ∩ {x | A ≤ χ x} ⊆ small ∪ large := by
    intro x hx
    rcases le_or_gt (complexFiberEnergy f n (π x)) τ with low|up
    · have le := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 4)
      rw [← fiberEnergy_eq_four] at le
      exact Or.inl ⟨⟨sub hx.1,le⟩,hx.2⟩
    exact Or.inr ⟨hx.1,up⟩
  have bad : μ.real small ≤ μ.real B / 8 := by
    refine (loss src bounds op inc sm nn supp (4*τ) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ L * (4 * τ))).trans_eq ?_
    unfold τ μ
    field_simp
    ring
  have both : 7/8 * μ.real B ≤ μ.real small + μ.real large :=
    high.trans ((measureReal_mono cover).trans (measureReal_union_le _ _))
  change 3/4 * μ.real B ≤ μ.real large
  linarith only [bad,both]

end ComplexCover
end Kahler
