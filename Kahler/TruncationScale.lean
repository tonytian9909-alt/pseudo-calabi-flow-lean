module

public import Kahler.NormalizedProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Changing the truncation levels in a continuous non-pluripolar product

With ddᶜ = i∂∂̄/c the potential v in the source has coordinate potential
v/c. Cutting v/c at −k cuts v at −ck, including in the strict superlevel
set. For continuous potentials on a compact space one can instead cut v
at any real depths tending to infinity. The restricted measures agree
eventually, even when the depths are not monotone.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter MeasureTheory Set
open scoped Topology

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
  {v : M → ℝ} {L : Filter J} {R : J → ℝ}

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M}

theorem truncated_div (b : a.Potential) (v : M → ℝ) (hc : 0 < c) (k : ℕ) :
    b.truncated (fun x => v x / c) k = fun x => max (v x) (-(c*k)) / c := by
  rw [b.truncated_eq]
  funext x
  rw [← max_div_div_right hc.le,neg_div,mul_div_cancel_left₀ _ hc.ne']

theorem aboveLevel_div (b : a.Potential) (v : M → ℝ) (hc : 0 < c) (k : ℕ) :
    b.aboveLevel (fun x => v x / c) k = {x | -(c*k) < v x} := by
  rw [b.aboveLevel_eq]
  ext x
  rw [mem_ofPred_eq,mem_ofPred_eq,lt_div_iff₀ hc,neg_mul,mul_comm]

end

variable [MetricSpace M] {a : ComplexCover ι κ M} {b : a.Potential}
  [MeasurableSpace M] {μ : Measure M}

/-- The strict cutoff is applied to the scalar in the source convention.
Only the scalar in the Bedford–Taylor product is divided by c. -/
structure IsScaledProduct (b : a.Potential) (L : Filter J) (R : J → ℝ) (c : ℝ)
    (v : M → ℝ) (μ : Measure M) : Prop where
  positive : b.PositiveCurrent (fun x => v x / c)
  finite : IsFiniteMeasure μ
  truncations : ∃ σ : J → Measure M,
    (∀ j, b.IsBedfordTaylor (fun x => max (v x) (-R j) / c) (σ j)) ∧
    ∀ g : C(M, ℝ), Tendsto (fun j => ∫ x in {x | -R j < v x}, g x ∂σ j)
      L (𝓝 (∫ x, g x ∂μ))

/-- Exact equality of cutoff conventions, without compactness or a limit argument. -/
theorem scaledProduct_mul_iff (hc : 0 < c) :
    b.IsScaledProduct atTop (fun k : ℕ => c*k) c v μ ↔
      b.IsNonPluripolar (fun x => v x / c) μ := by
  constructor
  · intro h
    refine ⟨h.positive,h.finite,?_⟩
    simp_rw [b.truncated_div v hc,b.aboveLevel_div v hc]
    exact h.truncations
  · intro h
    refine ⟨h.positive,h.finite,?_⟩
    have seq := h.truncations
    simp_rw [b.truncated_div v hc,b.aboveLevel_div v hc] at seq
    exact seq

variable [CompactSpace M]

omit [MeasurableSpace M] in
/-- A single strict integer cutoff gives a threshold for all real depths. -/
theorem ContinuousPSH.eventually_truncated_div
    (h : b.ContinuousPSH (fun x => v x / c)) (hc : 0 < c) (hr : Tendsto R L atTop) :
    ∀ᶠ j in L, (fun x => Max.max (v x) (-R j) / c) = (fun x => v x / c) ∧
      {x | -R j < v x} = univ := by
  obtain ⟨k,_,set⟩ := h.eventually_truncated.exists
  rw [b.aboveLevel_div v hc] at set
  filter_upwards [hr.eventually (eventually_ge_atTop (c*k))] with j hj
  have lt (x : M) : -R j < v x :=
    (neg_le_neg hj).trans_lt (show x ∈ {x | -(c*k) < v x} by rw [set]; exact mem_univ _)
  exact ⟨funext fun x => by rw [max_eq_left (lt x).le],eq_univ_of_forall lt⟩

variable [BorelSpace M]

theorem IsBedfordTaylor.scaled_truncations_eq
    (h : b.IsBedfordTaylor (fun x => v x / c) μ) (hc : 0 < c) (hr : Tendsto R L atTop)
    {σ : J → Measure M} (seq : ∀ j, b.IsBedfordTaylor (fun x => max (v x) (-R j) / c) (σ j)) :
    ∀ᶠ j in L, (σ j).restrict {x | -R j < v x} = μ := by
  filter_upwards [h.psh.eventually_truncated_div hc hr] with j hj
  have eq := seq j
  rw [hj.1] at eq
  rw [hj.2,Measure.restrict_univ,eq.unique h]

variable [Fintype κ] [Nonempty M]

/-- The affine solver supplies products at every depth, including those
where the truncation is still active. No monotonicity of R is needed. -/
theorem AffineMA.scaledProduct_iff (solve : b.AffineMA) (hb : b.Smooth) [L.NeBot]
    (hc : 0 < c) (hr : Tendsto R L atTop) :
    b.IsScaledProduct L R c v μ ↔ b.IsNonPluripolar (fun x => v x / c) μ := by
  obtain ⟨_,_,fin,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  constructor
  · intro h
    obtain ⟨σ,seq,lim⟩ := h.truncations
    have target := solve.nonPluripolar hb h.positive.psh fin scale.metric
    suffices μ = _ from this.symm ▸ target
    let := h.finite
    let := target.finite
    apply measure_eq_of_integral_continuous
    intro g
    apply tendsto_nhds_unique (lim g)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [target.bedfordTaylor.scaled_truncations_eq hc hr seq] with j hj
    exact congrArg (fun m => ∫ x, g x ∂m) hj.symm
  · intro h
    have lifted (j : J) : b.ContinuousPSH (fun x => max (v x) (-R j) / c) := by
      simp_rw [← max_div_div_right hc.le]
      exact h.psh.max_const _
    have seq := fun j => solve.bedfordTaylor hb (lifted j) fin scale.metric
    refine ⟨h.positive,h.finite,_,seq,fun g => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [h.bedfordTaylor.scaled_truncations_eq hc hr seq] with j hj
    exact congrArg (fun m => ∫ x, g x ∂m) hj.symm

/-- Di Nezza–Guedj–Lu §1.2 uses integer levels for v itself and ddᶜ = i∂∂̄/π. -/
abbrev IsPiProduct (b : a.Potential) (v : M → ℝ) (μ : Measure M) : Prop :=
  b.IsScaledProduct atTop (fun k : ℕ => (k : ℝ)) Real.pi v μ

theorem AffineMA.piProduct_iff (solve : b.AffineMA) (hb : b.Smooth) :
    b.IsPiProduct v μ ↔ b.IsNonPluripolar (fun x => v x / Real.pi) μ :=
  solve.scaledProduct_iff hb Real.pi_pos tendsto_natCast_atTop_atTop

theorem AffineMA.piProduct_normalized_iff (solve : b.AffineMA) (hb : b.Smooth) :
    b.unitWedge.IsPiProduct v μ ↔
      b.unitWedge.IsNonPluripolar (fun x => v x / Real.pi) μ := by
  have scaled : b.unitWedge.AffineMA := solve.scale b.unitScale_pos (b.rescale_metric b.unitScale_pos)
  exact scaled.piProduct_iff (unitWedge_smooth hb)

end Kahler.ComplexCover.Potential
