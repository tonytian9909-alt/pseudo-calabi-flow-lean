module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Passing closed pointwise relations to limits in two measures

The first field is pulled back along a chart. Only null sets need to
pull back to null sets. No bound on the change of density is required.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X Y E F I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {e : Y → X}
  {l : Filter I} [NeBot l] [IsCountablyGenerated l]

/-- Extract a common sequence for the two pointwise limits. The closed
relation can depend on the chart point, with no continuity in that point. -/
theorem ae_closedRelation_of_tendstoInMeasure [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {A : I → X → E} {B : I → Y → F} {a : X → E} {b : Y → F}
    (pull : ∀ P : X → Prop, (∀ᵐ x ∂μ, P x) → ∀ᵐ y ∂ν, P (e y))
    (hA : TendstoInMeasure μ A l a) (hB : TendstoInMeasure ν B l b)
    (R : Y → E → F → Prop)
    (closed : ∀ᵐ y ∂ν, IsClosed {p : E × F | R y p.1 p.2})
    (rel : ∀ i, ∀ᵐ y ∂ν, R y (A i (e y)) (B i y)) :
    ∀ᵐ y ∂ν, R y (a (e y)) (b y) := by
  obtain ⟨φ, hφ, left⟩ := hA.exists_seq_tendsto_ae'
  obtain ⟨ψ, hψ, right⟩ := (hB.comp hφ).exists_seq_tendsto_ae
  have along : ∀ᵐ y ∂ν, ∀ j, R y (A (φ (ψ j)) (e y)) (B (φ (ψ j)) y) :=
    ae_all_iff.mpr fun j => rel (φ (ψ j))
  filter_upwards [pull _ left, right, closed, along] with y ha hb hc hr
  exact hc.mem_of_tendsto ((ha.comp hψ.tendsto_atTop).prodMk_nhds hb) (Eventually.of_forall hr)

/-- Strong Lᵖ convergence of two fields preserves a closed pointwise
relation across a chart. The exponents are independent and may be ∞. -/
theorem ae_closedRelation_of_tendstoLp [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {A : I → Lp E p μ} {B : I → Lp F q ν} {a : Lp E p μ} {b : Lp F q ν}
    (pull : ∀ P : X → Prop, (∀ᵐ x ∂μ, P x) → ∀ᵐ y ∂ν, P (e y))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (R : Y → E → F → Prop)
    (closed : ∀ᵐ y ∂ν, IsClosed {z : E × F | R y z.1 z.2})
    (rel : ∀ i, ∀ᵐ y ∂ν, R y (A i (e y)) (B i y)) :
    ∀ᵐ y ∂ν, R y (a (e y)) (b y) :=
  ae_closedRelation_of_tendstoInMeasure pull (tendstoInMeasure_of_tendsto_Lp hA)
    (tendstoInMeasure_of_tendsto_Lp hB) R closed rel

end Kahler
