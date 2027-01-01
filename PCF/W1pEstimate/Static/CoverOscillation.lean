module

public import Kahler.CoverScalar
public import PCF.W1pEstimate.Static.OscillationGeometry

/-! # Oscillation tests on a compact complex cover

The Haar measure used in potential charts may have arbitrary normalization.
Both slices use the same reciprocal background mass. The pressure is a
single real scalar on the manifold, tested with both signs.
-/
@[expose] public section
noncomputable section
open Kahler MeasureTheory Measure Set
open PotentialChart (complexify)
open scoped ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

namespace PCF.ContinuationEstimates.Static.OscillationTests

variable [MetricSpace M] [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {P φ : M → ℝ}
  {μ : Measure M} {base moving : MovingSlice μ} {c R₀ : ℝ}

/-- Normalize both atlases with one Haar measure and realize the potential
as a scalar in each of them. The pressure tests can use the same transitions. -/
theorem cover_charts (h : b.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (background : (b.volume ν univ)⁻¹ • b.volume ν = μ)
    (fixed : base.volume = μ) (log : moving.F = b.ratio u)
    (baseLength : base.grad = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y)
      (fun x => (b.frame u x).reference.w))
    (length : moving.grad = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y) (fun x => (b.frame u x).w))
    (domain : ∀ f : M → ℝ, Continuous f →
      (∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) → f ∈ base.domain ∧ f ∈ moving.domain)
    : ∃ ω : Measure (ι → ℂ), ω.IsAddHaarMeasure ∧
      ∃ (A : PotentialAtlas κ moving.volume ω (b.frame u))
        (B : PotentialAtlas κ base.volume ω (fun x => (b.frame u x).reference)),
        Charts A (b.param u) ∧ Charts B (b.param u) ∧ Nonempty (A.Transitions (b.param u)) ∧
        B.Scalar φ (fun x => (b.frame u x).phi) ∧
        Scalar A (b.param u) φ (fun x => (b.frame u x).phi) := by
  let := nonempty_of_isProbabilityMeasure base.volume
  let := b.volume_open_pos ν
  let := b.volume_finite ν
  let r := (b.volume ν univ)⁻¹
  let := IsAddHaarMeasure.smul ν (c := r)
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (isOpen_univ.measure_ne_zero _ univ_nonempty))
  have hv : u.volume (r • ν) = moving.volume := by
    rw [u.volume_smul ν r, b.volume_ratio ν u, ← withDensity_smul_measure,
      show r • b.volume ν = μ from background, MovingSlice.volume, log]
  obtain ⟨A, cut, ⟨tr⟩, dom⟩ : ∃ A : PotentialAtlas κ moving.volume (r • ν) (b.frame u),
      A.Cutoffs (b.param u) ∧ Nonempty (A.Transitions (b.param u)) ∧
      ∀ f : M → ℝ, Continuous f →
        (∀ i, ContDiffOn ℝ 1 (f ∘ (A.chart i).param) (A.chart i).U) →
        f ∈ base.domain ∧ f ∈ moving.domain := by
    rw [← hv]
    exact ⟨h.atlas w _, h.cutoffs w _, ⟨h.transitions w _⟩, domain⟩
  have mov := Charts.of_frameLength (a := moving) cut length (fun f cf df => (dom f cf df).2)
  have hf (x : M) : moving.F x = ((b.frame u x).F 0).re := by
    rw [log, b.F_eq u x, Complex.ofReal_re]
  obtain ⟨B, bas, φ₀, φ₁⟩ := potential_charts mov tr fixed hf
    (.of_frameLength (b.param_center u) baseLength)
    (fun _ _ _ => by rw [baseLength]; exact Real.sqrt_nonneg _)
    (fun f cf df => (dom f cf df).1) h.phi
  exact ⟨r • ν, inferInstance, A, B, mov, bas, ⟨tr⟩, φ₀, φ₁⟩

/-- Use one atlas for the four tests. The domain input concerns only the
original cover. Both gradient lengths use the same point parametrizations.
The equality for μ fixes the normalization of the given probability slices,
without imposing a value on the unscaled Kähler volume. -/
theorem of_cover (h : b.Represents u φ) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (background : (b.volume ν univ)⁻¹ • b.volume ν = μ)
    (fixed : base.volume = μ) (log : moving.F = b.ratio u)
    (baseLength : base.grad = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y)
      (fun x => (b.frame u x).reference.w))
    (length : moving.grad = MovingSlice.frameLength (b.param u) (fun _ => 0)
      (fun x => (b.frame u x).X) (fun x => (b.frame u x).Y) (fun x => (b.frame u x).w))
    (domain : ∀ f : M → ℝ, Continuous f →
      (∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) → f ∈ base.domain ∧ f ∈ moving.domain)
    (dp : ∀ i, ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source)
    (poisson : ∀ x, (b.frame u x).lap (complexify (P ∘ b.param u x)) =
      R₀ - (b.frame u x).traceRicci)
    (ric : ∀ x i, |((b.frame u x).ricci (b.frame u x).g₀ i i).re| ≤ c) :
    OscillationTests base moving (Fintype.card ι) c R₀ φ P (fun x => Wedge.trace (b.frame u x).a)
      (fun x => Wedge.trace (b.frame u x).w) (fun x => (b.frame u x).traceRicci) := by
  obtain ⟨ω, _, A, B, mov, bas, ⟨tr⟩, φ₀, φ₁⟩ :=
    cover_charts h w ν background fixed log baseLength length domain
  have d := b.smooth_pull u (by norm_num : (2 : WithTop ℕ∞) ≤ 4) dp
  exact of_charts bas mov φ₀ φ₁.scalar φ₁.agrees
    ⟨tr.scalar d (fun _ => Filter.EventuallyEq.rfl), d, fun _ => Filter.EventuallyEq.rfl⟩
    poisson ric

end PCF.ContinuationEstimates.Static.OscillationTests
