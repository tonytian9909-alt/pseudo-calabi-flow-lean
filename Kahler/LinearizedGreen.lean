module

public import Kahler.CoverGreen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Green's formula for smooth real tests

The gradient norm uses a unitary frame at one point. Its continuity
follows from the product formula for the Laplacian.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory ScalarHessian Filter
open scoped RealInnerProductSpace Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f g : M → ℝ}

/-- Squared norm of the complex gradient with the Laplacian convention
Δ(f²) = 2f Δf + 2|∂f|². -/
def gradEnergy (f : M → ℝ) (x : M) : ℝ :=
  (b.frame b x).movingPairing (b.pull b f x) (b.pull b f x)

theorem gradEnergy_nonneg (f : M → ℝ) (x : M) : 0 ≤ b.gradEnergy f x :=
  Wedge.metric_nonneg (fun i => (inv_pos.mpr ((b.frame b x).pos i)).le) _

variable (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source)
  (hg : ∀ i, ContDiffOn ℝ 2 (g ∘ a.e i) (a.e i).source)
omit [DecidableEq ι] in
theorem _root_.Kahler.ComplexCover.continuous_test (a : ComplexCover ι κ M)
    {v : M → ℝ} (h : ∀ i, ContDiffOn ℝ 2 (v ∘ a.e i) (a.e i).source) :
    Continuous v := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((a.e _).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr
  exact (h _).continuousOn.continuousAt ((a.e _).open_source.mem_nhds (a.point_mem x))

include hf

theorem laplacian_sq (x : M) :
    b.laplacian (fun y => f y^2) x = 2 * f x * b.laplacian f x + 2 * b.gradEnergy f x := by
  have h (i) : ContDiffOn ℝ 2 ((fun y => f y^2) ∘ a.e i) (a.e i).source := (hf i).pow 2
  let z := b.pull b f x
  let s := b.frame b x
  have e : b.pull b (fun y => f y^2) x = fun y => z y * z y := by
    ext y
    simp [z, pull, PotentialChart.complexify, sq]
  have d := b.smooth_pull b (by norm_num) hf x
  have r : ∀ᶠ y in 𝓝 (0 : ι → ℂ), star (z y) = z y :=
    Eventually.of_forall fun _ => Complex.conj_ofReal _
  have j : s.lap (fun y => z y * z y) = (z 0).re * s.lap z + (z 0).re * s.lap z +
      2 * b.gradEnergy f x := lap_mul s.X s.Y s.w d d r r
  rw [← b.frame_lap b h, e, j, show z 0 = (f x : ℂ) from b.pull_center _ _ _,
    Complex.ofReal_re, show s.lap z = _ from b.frame_lap b hf x]
  ring

theorem continuous_gradEnergy : Continuous (b.gradEnergy f) := by
  have c : Continuous (fun x => b.laplacian (fun y => f y^2) x -
      2 * f x * b.laplacian f x) := (b.continuous_laplacian (f := fun x => f x^2) (fun i => (hf i).pow 2)).sub
    ((continuous_const.mul (a.continuous_test hf)).mul (b.continuous_laplacian hf))
  apply (c.div_const 2).congr
  intro x
  rw [b.laplacian_sq hf]
  ring

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

private theorem green_pair (hg : ∀ i, ContDiffOn ℝ 2 (g ∘ a.e i) (a.e i).source) :
    (∫ x, g x * b.laplacian f x ∂b.volume ν) =
      -∫ x, (b.frame b x).movingPairing (b.pull b g x) (b.pull b f x) ∂b.volume ν := by
  simpa only [one_mul] using!
    b.green_laplacian w ν hf hg (fun y => y) (fun _ => 1)
      (fun _ => hasDerivAt_id' _) continuous_const

theorem integral_gradEnergy :
    (∫ x, f x * b.laplacian f x ∂b.volume ν) = -∫ x, b.gradEnergy f x ∂b.volume ν :=
  b.green_pair hf w ν hf

include hg in
theorem integral_laplacian_symm :
    (∫ x, g x * b.laplacian f x ∂b.volume ν) =
      ∫ x, f x * b.laplacian g x ∂b.volume ν := by
  rw [b.green_pair hf w ν hg, b.green_pair hg w ν hf]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun _ => Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (real_inner_comm _ _)

end Kahler.ComplexCover.Potential
