module

public import Kahler.VariationDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.DenseEmbedding

/-! # Fourth-order tests in real Lᵖ

Uniform density gives Lᵖ density for every finite Borel measure on a compact
metric space. For order comparisons we need approximants nonnegative at every
point. On continuous functions write the positive part as the square of the
real square root, then approximate the root uniformly by fourth-order tests.
Only the positive part, which is continuous in Lᵖ, is taken on arbitrary Lᵖ data.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Filter
open scoped ENNReal Topology

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X] (a : ComplexCover ι κ X)

/-- Forget the derivatives of a fourth-order test. -/
def test4ToContinuousMap : a.Test4 →ₗ[ℝ] C(X, ℝ) where
  toFun g := ⟨g.val, a.continuous_test4 g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The test map takes values in the actual Lᵖ space, identifying functions
that agree almost everywhere. No full-support assumption is needed. -/
def test4ToLp : a.Test4 →ₗ[ℝ] Lp ℝ p μ :=
  (ContinuousMap.toLp p μ ℝ).toLinearMap.comp a.test4ToContinuousMap

theorem coeFn_test4ToLp (g : a.Test4) : ⇑(a.test4ToLp μ p g) =ᵐ[μ] g.val :=
  ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ (a.test4ToContinuousMap g)

theorem test4ToLp_nonneg {g : a.Test4} (hg : ∀ x, 0 ≤ g.val x) : 0 ≤ a.test4ToLp μ p g := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [a.coeFn_test4ToLp μ p g] with x hx
  exact (hg x).trans_eq hx.symm

variable {p}

theorem denseRange_test4ToLp (hp : p ≠ ∞) : DenseRange (a.test4ToLp μ p) :=
  (ContinuousMap.toLp_denseRange ℝ μ ℝ hp).comp a.denseRange_test4
    (ContinuousMap.toLp p μ ℝ).continuous

/-- A closed property on Lᵖ that holds on every pointwise nonnegative test
holds on the full positive cone. -/
theorem induction_nonneg_test4ToLp (hp : p ≠ ∞) {P : Lp ℝ p μ → Prop}
    (closed : IsClosed {u | P u}) (test : ∀ g : a.Test4, (∀ x, 0 ≤ g.val x) → P (a.test4ToLp μ p g))
    {f : Lp ℝ p μ} (hf : 0 ≤ f) : P f := by
  have eq : Lp.posPart f = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart f, (Lp.coeFn_nonneg f).mpr hf] with x hx hx'
    exact hx.trans (max_eq_left hx')
  rw [← eq]
  refine (ContinuousMap.toLp_denseRange ℝ μ ℝ hp).induction_on
    (p := fun u => P (Lp.posPart u)) f (closed.preimage Lp.continuous_posPart) ?_
  intro u
  let v : C(X, ℝ) := ⟨fun x => Real.sqrt (u x), u.continuous.sqrt⟩
  have sq : Lp.posPart (ContinuousMap.toLp p μ ℝ u) = ContinuousMap.toLp p μ ℝ (v ^ 2) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (ContinuousMap.toLp p μ ℝ u),
      ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ u,
      ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ (v ^ 2)] with x hx hu hv
    rw [hx, hu, hv, pow_apply]
    exact Real.sq_sqrt'.symm
  rw [sq]
  refine a.denseRange_test4.induction_on (p := fun w => P (ContinuousMap.toLp p μ ℝ (w ^ 2)))
    v (closed.preimage ((ContinuousMap.toLp p μ ℝ).continuous.comp (continuous_id.pow 2))) ?_
  intro g
  let w : a.Test4 := ⟨fun x => g.val x ^ 2, fun i => (g.property i).pow 2⟩
  exact test w (fun x => sq_nonneg (g.val x))

/-- Approximate a nonnegative Lᵖ function by tests nonnegative everywhere. -/
theorem approximate_nonneg_test4ToLp (hp : p ≠ ∞) {f : Lp ℝ p μ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∃ g : ℕ → a.Test4, (∀ n x, 0 ≤ (g n).val x) ∧
      Tendsto (fun n => a.test4ToLp μ p (g n)) atTop (𝓝 f) := by
  let S := a.test4ToLp μ p '' {g : a.Test4 | ∀ x, 0 ≤ g.val x}
  have h : f ∈ closure S :=
    a.induction_nonneg_test4ToLp μ hp (P := fun u => u ∈ closure S) isClosed_closure
      (fun g hg => subset_closure ⟨g, hg, rfl⟩) ((Lp.coeFn_nonneg f).mp hf)
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp h
  choose g hg eq using hu
  exact ⟨g, hg, (funext eq).symm ▸ lim⟩

end Kahler.ComplexCover
