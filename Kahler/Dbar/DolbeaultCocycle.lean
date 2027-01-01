module

public import Kahler.Dbar.DolbeaultPrimitive
public import Kahler.CoverAtlas
public import Kahler.AtlasSmooth
import Kahler.HolomorphicSmooth
import Kahler.ChartPartition

/-! # From a holomorphic additive cocycle to local complex potentials

A single smooth partition on the real atlas splits the imaginary jumps.
The stipulated real primitives do not change. All regularity and cocycle
conditions are used only on their respective chart intersections.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Set ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace M]

section Cutoffs
variable [T2Space M] [SigmaCompactSpace M] (a : ComplexCover ι κ M)

/-- A smooth partition on the original chart index set, using the
underlying real smooth atlas of a complex cover. -/
def smoothCutoffs : a.Partition :=
  let := a.realAtlas
  let := a.realAtlas_smooth
  let p := ChartPartition.of_cover 𝓘(ℝ, ι → ℂ) a.e a.covers
  ⟨p.w,p.continuous,p.one,p.support,fun i j =>
    (((p.smooth i).comp_contMDiffOn (a.contMDiffOn_param_smooth j)).contDiffOn).of_le (by simp)⟩

theorem smoothCutoffs_smooth (i j : κ) :
    ContDiffOn ℝ ∞ (a.smoothCutoffs.w i ∘ a.e j) (a.e j).source := by
  let := a.realAtlas
  let := a.realAtlas_smooth
  let p := ChartPartition.of_cover 𝓘(ℝ, ι → ℂ) a.e a.covers
  exact ((p.smooth i).comp_contMDiffOn (a.contMDiffOn_param_smooth j)).contDiffOn

end Cutoffs

variable {a : ComplexCover ι κ M}

namespace Partition
variable (p : a.Partition) (H : κ → κ → M → ℂ)

/-- A real zero-cochain whose coboundary is the imaginary part of H. -/
def cocycleIm (i : κ) (x : M) := ∑ k, p.w k x * (H i k x).im

theorem cocycleIm_sub
    (htri : ∀ i j k x, x ∈ (a.e i).target → x ∈ (a.e j).target → x ∈ (a.e k).target →
      H i k x - H j k x = H i j x)
    {i j : κ} {x : M} (hi : x ∈ (a.e i).target) (hj : x ∈ (a.e j).target) :
    p.cocycleIm H i x - p.cocycleIm H j x = (H i j x).im := by
  unfold cocycleIm
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, p.w k x * (H i j x).im := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : x ∈ (a.e k).target
      · rw [← mul_sub, ← Complex.sub_im, htri i j k x hi hj hk]
      · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.support k x) hk)
        simp [show p.w k x = 0 from z.eq_of_nhds]
    _ = _ := by rw [← Finset.sum_mul, p.one, one_mul]

theorem cocycleIm_smooth
    (hp : ∀ i j, ContDiffOn ℝ ∞ (p.w i ∘ a.e j) (a.e j).source)
    (hhol : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
      DifferentiableAt ℂ (H i j ∘ a.e i) y) (i : κ) :
    ContDiffOn ℝ ∞ (p.cocycleIm H i ∘ a.e i) (a.e i).source := by
  apply (a.e i).open_source.contDiffOn_iff.mpr
  intro y hy
  refine ContDiffAt.sum fun k _ => ?_
  by_cases hk : a.e i y ∈ (a.e k).target
  · have op := ((a.e i).trans (a.e k).symm).open_source
    have d := smooth_of_complex_differentiable (f := H i k ∘ a.e i) op
      (fun z hz => (hhol i k z hz.1 hz.2).differentiableWithinAt)
    have c := (d.restrict_scalars ℝ).contDiffAt (op.mem_nhds ⟨hy,hk⟩)
    exact ((hp k i).contDiffAt ((a.e i).open_source.mem_nhds hy)).mul
      (Complex.imCLM.contDiff.contDiffAt.comp y c)
  · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@p.support k _) hk)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [z.comp_tendsto ((a.e i).continuousAt hy).tendsto] with u hu
    exact (congrArg (· * (H i k (a.e i u)).im) hu).trans (zero_mul _)

/-- A splitting with prescribed real part, on the original domains. -/
def splitCocycle (w : κ → M → ℝ) (i : κ) (x : M) : ℂ :=
  (w i x : ℂ) + (p.cocycleIm H i x : ℂ) * Complex.I

@[simp]
theorem splitCocycle_re (w : κ → M → ℝ) (i : κ) (x : M) :
    (p.splitCocycle H w i x).re = w i x := by simp [splitCocycle]

theorem splitCocycle_sub (w : κ → M → ℝ)
    (hre : ∀ i j x, x ∈ (a.e i).target → x ∈ (a.e j).target →
      (H i j x).re = w i x - w j x)
    (htri : ∀ i j k x, x ∈ (a.e i).target → x ∈ (a.e j).target → x ∈ (a.e k).target →
      H i k x - H j k x = H i j x)
    {i j : κ} {x : M} (hi : x ∈ (a.e i).target) (hj : x ∈ (a.e j).target) :
    p.splitCocycle H w i x - p.splitCocycle H w j x = H i j x :=
  Complex.ext (by simp [hre i j _ hi hj])
    (by simp [splitCocycle,p.cocycleIm_sub H htri hi hj])

end Partition

namespace Form
variable [DecidableEq ι] [T2Space M] [SigmaCompactSpace M] (T : a.Form)
  (w : κ → M → ℝ) (H : κ → κ → M → ℂ)
  (hw : ∀ i, ContDiffOn ℝ 4 (w i ∘ a.e i) (a.e i).source)
  (hgram : ∀ i y, y ∈ (a.e i).source →
    T.coeff i y = gram X Y (complexify (w i ∘ a.e i)) y)
  (hhol : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    DifferentiableAt ℂ (H i j ∘ a.e i) y)
  (hre : ∀ i j x, x ∈ (a.e i).target → x ∈ (a.e j).target →
    (H i j x).re = w i x - w j x)
  (htri : ∀ i j k x, x ∈ (a.e i).target → x ∈ (a.e j).target → x ∈ (a.e k).target →
    H i k x - H j k x = H i j x)

/-- Split the imaginary part of the holomorphic cocycle and retain
the real potentials with their prescribed complex Hessians. -/
def dolbeaultPrimitiveOfCocycle : T.DolbeaultPrimitive where
  f i y := a.smoothCutoffs.splitCocycle H w i (a.e i y)
  smooth i := (smooth_complexify (hw i)).add
    ((smooth_complexify ((a.smoothCutoffs.cocycleIm_smooth H a.smoothCutoffs_smooth
      hhol i).of_le (by simp))).mul contDiffOn_const)
  gram_eq i y hy := by
    simpa only [Function.comp_def,Partition.splitCocycle_re] using hgram i y hy
  jump i j y hi hj := by
    refine (hhol i j y hi hj).congr_of_eventuallyEq ?_
    filter_upwards [(a.e i).open_source.mem_nhds hi,
      ((a.e i).continuousAt hi).eventually ((a.e j).open_target.mem_nhds hj)] with z hz hjz
    have hiz := (a.e i).map_source hz
    simp only [Pi.sub_apply,Function.comp_apply,tr,(a.e j).right_inv hjz]
    exact a.smoothCutoffs.splitCocycle_sub H w hre htri hiz hjz

theorem dolbeaultPrimitiveOfCocycle_jump {i j : κ} {y : ι → ℂ}
    (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    let f := (T.dolbeaultPrimitiveOfCocycle w H hw hgram hhol hre htri).f
    f i y - f j (a.tr i j y) = H i j (a.e i y) := by
  simp only [dolbeaultPrimitiveOfCocycle,tr,Function.comp_apply,(a.e j).right_inv hj]
  exact a.smoothCutoffs.splitCocycle_sub H w hre htri ((a.e i).map_source hi) hj

end Form

end Kahler.ComplexCover
