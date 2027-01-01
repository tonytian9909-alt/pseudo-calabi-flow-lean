module

public import PCF.W1pEstimate.Evolution.DensityRegular
public import PCF.W1pEstimate.Evolution.DensityPotential

/-! # From local potentials to the evolving weighted density moment

Pointwise evolution, both signed integration formulas, the moment
derivative and its continuity use the same slice family. The constants
are checked separately so they can be chosen before the modulus.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.DensityChart
open Kahler TimeIntegral MeasureTheory Measure Set
open scoped ComplexConjugate Topology Matrix.Norms.Operator

variable {ι E X κ V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X] [MetricSpace X]
  [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {m t C : ℝ} {a : ℝ → Slice X} {b : Parameters} {ν : Measure X} {I : Set ℝ}

def frame (q : X → DensityChart ι E t m) : DensityFrame ι X E :=
  ⟨fun x => (q x).s, fun x => (q x).P⟩

/-- These three costs and the static density cost are independent of
the pressure test weight K, the approximant, and the smoothing radius. -/
structure Costs (b : Parameters) (n : ℕ) (C m : ℝ) : Prop where
  nonneg : 0 ≤ C
  curvature : max |m| C ≤ b.curvature
  bochner : cost b.δ b.B C m ≤ b.bochner
  contraction : Slice.contractionCost b.p b.δ b.B (max |m| C) n ≤ b.contraction

/-- The time derivatives are proved from the data of each DensityChart.
No derivative of the assignment of charts at a point is used. -/
structure OnSlice (κ V : Type*) [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] (a : ℝ → Slice X) (δ C : ℝ)
    (q : X → DensityChart ι E t m) (ω : Measure V) where
  atlas : Static.Pressure.Atlas κ (a t).μ ω (frame q).s
  localMap : X → E → X
  cutoffs : atlas.Cutoffs localMap
  tests : (frame q).Tests δ (a t) atlas
  represents : ∀ x, (q x).Represents a x
  pressure : ∀ x, (a t).Q x = ((q x).s.normSq (q x).P (q x).s.x).re
  realP : ∀ x, ∀ᶠ y in 𝓝 (q x).s.x, conj ((q x).P y) = (q x).P y
  ricci : ∀ x, (q x).RicciBound C

variable {δ : ℝ} {ω : Measure V} {q : X → DensityChart ι E t m}

theorem OnSlice.regular (h : OnSlice κ V a δ C q ω) : (frame q).Regular δ :=
  h.tests.regular h.cutoffs (fun x => (q x).pressure.differentiableAt (by norm_num))
    h.realP (fun x => (q x).regular)

theorem OnSlice.frame_represents (h : OnSlice κ V a δ C q ω) :
    (frame q).Represents (a t) :=
  ⟨funext fun x => (h.represents x).log_eq, fun x => (h.represents x).g_eq,
    h.pressure, fun x => (h.represents x).trace⟩

theorem OnSlice.poisson (h : OnSlice κ V a δ C q ω) (hc : 0 ≤ C) :
    Static.Pressure.PoissonData (frame q).s (frame q).P C m :=
  ⟨hc, fun x => (q x).pressure, fun x => (q x).poisson,
    fun x => (h.ricci x).lower, fun x => (h.ricci x).upper⟩

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]
  [FiniteDimensional ℝ V] [BorelSpace V] [IsAddHaarMeasure ω]

theorem OnSlice.flow (h : OnSlice κ V a b.δ C q ω)
    (mv : Moving ν (fun r => (a r).μ) (fun r => (a r).u b.δ) (fun r => (a r).F) I)
    (ht : t ∈ _root_.interior I) (k : Costs b (Fintype.card ι) C m)
    (hf : ∀ x, |(a t).F x| ≤ b.B) :
    ∃ d, HasDerivAt (fun j => (a j).energy b.p b.δ) d t ∧ Nonempty (FlowTest b (a t) d) :=
  flow_of_charts q mv ht h.represents h.ricci hf k.curvature k.bochner
    (h.tests.spatial h.cutoffs h.frame_represents (fun x => (q x).regular) h.regular)
    h.regular.ch h.regular.cw h.regular.cs
    (h.tests.contractions h.cutoffs h.frame_represents (h.poisson k.nonneg) h.realP h.regular
      b.large b.good.positive.le hf k.contraction)

/-- Both time-related fields of Pressure.Tests, including the initial
value for continuity. Differentiation is restricted to the interior. -/
theorem time_and_flow {s L : ℝ}
    (k : Costs b (Fintype.card ι) C m)
    (family : Family ν (fun r => (a r).μ) (fun r => (a r).u b.δ)
      (fun r => (a r).F) (Ico s (s+L)))
    (cu : ContinuousOn (Function.uncurry (speed (fun r => (a r).u b.δ)))
      (Ioo s (s+L) ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed (fun r => (a r).F)))
      (Ioo s (s+L) ×ˢ univ))
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |(a t).F x| ≤ b.B)
    (charts : ∀ t ∈ Ioo s (s+L), ∃ q : X → DensityChart ι E t m,
      Nonempty (OnSlice κ V a b.δ C q ω)) :
    ContinuousOn (fun t => (a t).energy b.p b.δ) (Ico s (s+L)) ∧
      ∀ t ∈ Ioo s (s+L), ∃ d, HasDerivAt (fun j => (a j).energy b.p b.δ) d t ∧
        Nonempty (FlowTest b (a t) d) := by
  have mv := moving_of_charts (ι := ι) (E := E) (m := m) family
    (by rwa [interior_Ico]) (by rwa [interior_Ico]) (by
      rw [interior_Ico]
      intro r hr x
      obtain ⟨q, ⟨h⟩⟩ := charts r hr
      exact ⟨q x, h.represents x⟩)
  refine ⟨family.continuous_moment b.p b.p_pos.le, ?_⟩
  intro t ht
  obtain ⟨q, ⟨h⟩⟩ := charts t ht
  exact h.flow mv (by rwa [interior_Ico]) k (hf t ht)

end PCF.ContinuationEstimates.Pressure.DensityChart
