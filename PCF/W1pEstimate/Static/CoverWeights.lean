module

public import Kahler.Parabolic.FrozenMetric
public import PCF.W1pEstimate.Static.GradientPotential
public import PCF.W1pEstimate.Static.ForwardWeight
public import PCF.W1pEstimate.Static.PotentialGreen

/-! # Spatial representatives of both weighted tests -/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Filter Potential Static.Potential
open scoped Topology
variable {n : ℕ} {κ M : Type*}

section Scalar
variable [TopologicalSpace M] [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover (Fin n) κ M} {b u : a.Potential} {φ f : M → ℝ}
  {A : M → (Fin n → ℂ) → ℂ}

/-- A representative agreeing with a pullback as a germ also represents
the scalar obtained by reading its real part at each chart centre. -/
theorem Static.Potential.ChartGreen.scalar_of_cover (h : b.Represents u φ)
    (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (da : ∀ x, ContDiffAt ℝ 2 (A x) 0)
    (ha : ∀ x, A x =ᶠ[𝓝 0] b.pull u f x) :
    (h.atlas w ν).Scalar (ChartGreen.val (b.frame u) A) A := by
  have e : ChartGreen.val (b.frame u) A = f := by
    funext x
    change (A x 0).re = f x
    rw [(ha x).eq_of_nhds, b.pull_center, Complex.ofReal_re]
  rw [e]
  exact (h.transitions w ν).scalar da ha

end Scalar

namespace Static.Potential
variable [TopologicalSpace M] {a : ComplexCover (Fin n) κ M}
  {b u : a.Potential} {φ : M → ℝ} (h : b.Represents u φ)
include h

theorem forward_germ (l : ℝ) (x : M) :
    let s := b.frame u x
    s.forwardTest (Forward.exponent s l) =ᶠ[𝓝 0] b.pull u
      (fun y => Real.exp (Forward.H l (φ y) (b.ratio u y)) * Wedge.trace (b.frame u y).a) x := by
  have hs : (b.frame u x).S =ᶠ[𝓝 0]
      b.pull u (fun y => Wedge.trace (b.frame u y).a) x :=
    b.frozen_forward u u x
  filter_upwards [h.phi x, b.frame_F u x, hs] with z hp hf he
  rw [NormalPair.forwardTest, Forward.exponent, hp, hf, he]
  simp only [ComplexCover.Potential.pull, PotentialChart.complexify, Function.comp_apply,
    Forward.H, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_exp, sq]

theorem gradient_germ (B : GradientWeight) (K : ℝ) (x : M) :
    B.test (b.frame u x) K =ᶠ[𝓝 0] b.pull u (fun y => Real.exp (B.H (φ y) (b.ratio u y)) *
      (((b.frame u y).normSq (b.frame u y).phi 0).re + K)) x := by
  have hg := b.normSq_germ u (p := φ) (P := fun y => (b.frame u y).phi)
    (fun i => (h.smooth i).of_le (by norm_num)) h.phi x
  filter_upwards [h.phi x, b.frame_F u x, hg] with z hp hf he
  rw [GradientWeight.test, GradientWeight.exponent, hp, hf, he]
  simp only [ComplexCover.Potential.pull, PotentialChart.complexify, Function.comp_apply,
    GradientWeight.H, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_exp, sq]

end Static.Potential
end PCF.ContinuationEstimates
