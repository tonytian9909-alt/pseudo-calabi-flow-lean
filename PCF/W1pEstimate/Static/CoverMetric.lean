module

public import Kahler.CoverAtlas
public import Kahler.CoverTrace
public import PCF.W1pEstimate.Static.MetricAtlas

/-! # The inverse trace tests on a compact complex cover

The two local representatives determine the germs of φ, F and T. All
three tests, including the mixed cofactor, use the same coordinate
change. There is no equation or evolution input in this construction.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open Kahler MeasureTheory Filter Trace
open PotentialChart (complexify)
open scoped Topology

variable {n : ℕ} {M κ : Type*} [MetricSpace M]
  {a : ComplexCover (Fin n) κ M} {b u : a.Potential} {φ : M → ℝ}
  (h : b.Represents u φ)

theorem densityAt_frame (b u : a.Potential) (x : M) :
    densityAt (b.frame u x) = b.ratio u x := by
  change ((b.frame u x).F 0).re = _
  rw [b.F_eq u x, Complex.ofReal_re]

include h in
theorem Trace.weight_germ (p l : ℝ) (x : M) :
    (fun z => Complex.exp (exponent (b.frame u x) p l z)) =ᶠ[𝓝 0]
      complexify ((fun y => weightAt (b.frame u y) p l) ∘ b.param u x) := by
  filter_upwards [h.phi x, b.frame_F u x] with z he hf
  let y := b.param u x z
  change Complex.exp _ = (Real.exp (-l * ((b.frame u y).phi 0).re -
    p * ((b.frame u y).F 0).re) : ℂ)
  rw [exponent, he, hf, h.phi_eq y, b.F_eq u y, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_neg, neg_mul (p : ℂ), sub_eq_add_neg]
  rfl

include h in
theorem Trace.weighted_germ (p l : ℝ) (x : M) :
    weighted (b.frame u x) p l =ᶠ[𝓝 0]
      complexify (observable (b.frame u) p l ∘ b.param u x) := by
  filter_upwards [weight_germ h p l x, b.frame_T u x] with z he ht
  rw [weighted, he, ht]
  exact (Complex.ofReal_mul _ _).symm

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem Trace.ChartTests.of_cover (p l : ℝ) :
    ChartTests (h.atlas w ν) p l := by
  have tr := h.transitions w ν
  exact .of_scalars (h.cutoffs w ν)
    (tr.scalar (fun x => smooth_weighted _ p l) (weighted_germ h p l))
    (tr.scalar (fun x => (b.frame u x).smooth_F) (fun x => by
      change (b.frame u x).F =ᶠ[𝓝 0] complexify
        ((fun y => densityAt (b.frame u y)) ∘ b.param u x)
      simp_rw [densityAt_frame]
      exact b.frame_F u x))
    (tr.scalar (fun x => (smooth_exponent (b.frame u x) p l).cexp) (weight_germ h p l))

include h w in
theorem MetricSlice.of_cover (p : ℝ) {A K : ℝ}
    (ha : ∀ x, |φ x| ≤ A) (hr : ∀ x i j, -K ≤ (b.frame u x).R i j) :
    MetricSlice (b.volume ν) (u.volume ν) p A K (b.frame u) := by
  let := b.volume_finite ν
  refine .of_atlas ?_ hr ?_ (h.cutoffs w ν) (.of_cover h w ν p _)
  · intro x
    change |((b.frame u x).phi 0).re| ≤ A
    rw [h.phi_eq x, Complex.ofReal_re]
    exact ha x
  · simp_rw [densityAt_frame]
    exact b.volume_ratio ν u

end PCF.ContinuationEstimates.Static
