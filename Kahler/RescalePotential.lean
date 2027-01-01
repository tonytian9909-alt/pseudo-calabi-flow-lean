module

public import Kahler.CoverPSH
public import Kahler.SmoothPotential
import Kahler.GramLinear

/-! # Positive rescaling of a Kähler background

Scale the local primitives without changing the cover. The test for a
continuous potential only needs equality of the scaled metrics on chart
sources, so it also applies after changing the local primitives.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {c : ℝ}

private theorem gram_rescale (c : ℝ) (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    gram X Y (complexify fun z => c * b.v i z) y = c • b.metric i y := by
  have d : ContDiffAt ℝ 2 (b.localPotential i) y := (b.smooth_at hy).of_le (by decide)
  simpa only [metric, localPotential, zero_mul, add_zero, zero_smul] using
    gram_real_linear X Y c 0 d d

def rescale (hc : 0 < c) : a.Potential where
  v i z := c * b.v i z
  smooth i := contDiffOn_const.mul (b.smooth i)
  positive i y hy := by
    rw [b.gram_rescale c i y hy]
    exact (b.positive i y hy).smul hc
  gauge i j y hi hj := by
    have ht : ContDiffAt ℝ 4 (a.tr i j) y := (a.transition i j y hi hj).restrict_scalars ℝ
    have d : ContDiffAt ℝ 2 (b.localPotential i - b.localPotential j ∘ a.tr i j) y :=
      ((b.smooth_at hi).sub ((b.smooth_at (a.tr_mem hj)).comp y ht)).of_le (by decide)
    have lin := gram_linear X Y c 0 d d
    simp only [localPotential, b.gauge i j y hi hj, zero_mul, add_zero, smul_zero] at lin
    refine Eq.trans ?_ lin
    congr 2
    funext z
    simp only [complexify, Pi.sub_apply, Function.comp_apply, Complex.ofReal_mul, mul_sub]

theorem rescale_metric (hc : 0 < c) (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    (b.rescale hc).metric i y = (c : ℂ) • b.metric i y := by
  rw [Complex.coe_smul]
  exact b.gram_rescale c i y hy

theorem rescale_smooth (hb : b.Smooth) (hc : 0 < c) : (b.rescale hc).Smooth :=
  fun i => contDiffOn_const.mul (hb i)

variable {b} {k : a.Potential} {u : M → ℝ}

theorem ContinuousPSH.scale_sub_const (p : b.ContinuousPSH u) (hc : 0 < c)
    (hk : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) (s : ℝ) :
    k.ContinuousPSH (fun x => c * u x - s) :=
  (continuousPSH_iff_of_metric hk).mpr
    ⟨(continuous_const.mul p.continuous).sub continuous_const,
      (p.upperTest.scale hc).sub_const s⟩

end Kahler.ComplexCover.Potential
