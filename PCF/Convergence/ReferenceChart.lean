module

public import PCF.Convergence.SmoothSubsequence
public import PCF.ShortTime.LocalCauchy

/-! # Realizing the local hypotheses at a nonzero reference potential

Use the Banach coordinates of the short-time theory. The topology on H
in this file is the one tested by these coordinates, for example a fixed
lower Hölder exponent. The evolution and the auxiliary energy are kept in
their original normalization.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {H X E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [MulAction G H]
  {m : Model H X} {q : Observables H X} {A : PCF.ParabolicTheory.Operator E F}
  {l : H} {K : Set H} {defect : H → ℝ} {err : Errors H}

/-- The two local inputs center and finite in Reference can both use
the same coordinate difference at an arbitrary stationary point. -/
theorem Realization.finite_at [CompleteSpace E] (r : Realization m A)
    (th : A.Theory) (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (stationary : ∀ x, speed m l x = 0) :
    ∃ τ : ℝ, 0 < τ ∧ FiniteControl m (distanceAt r.coord l) τ := by
  have zero : A.velocity (r.coord l) = 0 := by
    apply r.sep
    intro x
    rw [r.velocity, map_zero]
    exact stationary x
  obtain ⟨L, pos, ⟨chart⟩⟩ := th.ready (r.coord l) (r.adm l)
  have window : A.Chart (r.coord l) (2*(L/2)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact chart
  exact ⟨L/2, half_pos pos, (r.equilibrium window zero).control (half_pos pos) c⟩

/-- Construct the strong topology directly from the local coordinates,
even if H already has a different pseudometric for properness. -/
def StrongInputs.of_chart {V Z : Type*} (u : H → E)
    (limits : letI := TopologicalSpace.induced u inferInstance; Limits m q err)
    (references : letI := TopologicalSpace.induced u inferInstance;
      ∀ l, IsCscK m q l → Nonempty (Reference G V Z m q l))
    (compare : Comparison m q err) : StrongInputs G V Z m q err :=
  ⟨TopologicalSpace.induced u inferInstance, TopologicalSpace.firstCountableTopology_induced _ _ u,
    limits, references, compare⟩

variable [TopologicalSpace H]

omit [NormedSpace ℝ E] in
/-- Mabuchi continuity in the chart supplies the initial energy threshold.
The later gauges can be chosen independently at each critical point. -/
theorem basin_of_chart (u : H → E) (top : Topology.IsInducing u)
    (compact : IsCompact K) (cont : Continuous m.mabuchi)
    (action : ∀ g : G, Continuous (fun h : H => g • h))
    (inv : ∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h)
    (critical : ∀ h ∈ K, m.mabuchi h ≤ m.mabuchi l → IsCscK m q h)
    (orbit : ∀ h ∈ K, IsCscK m q h → ∃ g : G, g • h = l)
    (error : ContinuousOn defect K) (zero : ∀ h ∈ K, IsCscK m q h → defect h = 0) :
    Basin G (relativeEnergy m l) (distanceAt u l) defect K := by
  have ce : Continuous (relativeEnergy m l) := cont.sub continuous_const
  have crit (h : H) (hk : h ∈ K) (he : relativeEnergy m l h ≤ 0) :=
    critical h hk (sub_nonpos.mp he)
  refine ⟨compact, ce.continuousOn, ?_, ?_, ?_, ?_, error,
    fun h hk he => zero _ hk (crit _ hk he)⟩
  · intro d hd
    have low : (relativeEnergy m l) ⁻¹' Iio d ∈ 𝓝 l :=
      ce.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [relativeEnergy]))
    rw [top.nhds_eq_comap l, mem_comap] at low
    obtain ⟨U, mem, sub⟩ := low
    obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp mem
    refine ⟨ε/2, half_pos he, fun h small => le_of_lt (sub (a := h) (hb ?_))⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact small.trans_lt (half_lt_self he)
  · exact fun g => ((top.continuous.comp (action g)).sub continuous_const).norm
  · intro g h
    rw [relativeEnergy, relativeEnergy, inv]
  · intro h hk he
    obtain ⟨g, hg⟩ := orbit _ hk (crit _ hk he)
    exact ⟨g, by rw [hg, distanceAt_self]⟩

/-- Construct the compact enclosure used by Reference.inside from
a static second-order bound near l and the common compactness input. -/
theorem Limits.enclosure (limits : Limits m q err) {size : H → ℝ} {τ R : ℝ}
    (ht : 0 < τ) (localBound : SecondOrder m q {h | size h < R}) :
    ∃ L, IsCompact L ∧ interiorStates m {h | size h < R} τ ⊆ L ∧
      ContinuousOn q.diss L ∧ (∀ h ∈ L, q.diss h = 0 → IsCscK m q h) := by
  obtain ⟨L, hL, sub, hd, _, stat⟩ :=
    limits.extract _ (regular_region ht) (smooth_region localBound ht)
  exact ⟨L, hL, sub, hd, stat⟩

end PCF.Flow.ParabolicTheory
