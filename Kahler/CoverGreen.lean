module

public import Kahler.CoverScalar
public import Kahler.CoverLaplacian
public import Kahler.ScalarPairing
import Mathlib.Tactic.NormNum

/-! # Green's formula on a compact complex cover

Use the same metric in both slots of the normal frame. This makes the
potential difference identically zero. The chart measure then supplies
Green's formula for the metric volume at any Haar normalization.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Filter

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {f g : M → ℝ}

theorem integrable_laplacian [Countable κ] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) :
    Integrable (b.laplacian f) (b.volume ν) := by
  let := b.volume_finite ν
  exact (b.continuous_laplacian hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [Fintype κ] (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- A chartwise C² function provides a scalar on the metric's own atlas. -/
theorem scalar_self (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) :
    (b.represents_self.atlas w ν).Scalar f (b.pull b f) :=
  (b.represents_self.transitions w ν).scalar (b.smooth_pull b (by norm_num) hf)
    (fun _ => EventuallyEq.rfl)

include w

/-- Green's formula allows the observable g to differ from the function f
whose Laplacian appears in the integral. -/
theorem green_laplacian (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source)
    (hg : ∀ i, ContDiffOn ℝ 2 (g ∘ a.e i) (a.e i).source) :
    Green (b.volume ν) g (b.laplacian f)
      (fun x => (b.frame b x).movingPairing (b.pull b g x) (b.pull b f x)) := by
  let := b.volume_finite ν
  have t := (b.scalar_self w ν hf).realTest (b.scalar_self w ν hg)
    (fun x => (b.smooth_pull b (by norm_num) hf x).differentiableAt (by norm_num))
    (fun _ => Eventually.of_forall fun _ => Complex.conj_ofReal _)
  simpa only [b.frame_lap b hf] using t.green (b.represents_self.cutoffs w ν)

theorem integral_laplacian (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) :
    (∫ x, b.laplacian f x ∂b.volume ν) = 0 :=
  (b.green_laplacian w ν hf hf).integral_eq_zero

end ComplexCover.Potential
end Kahler
