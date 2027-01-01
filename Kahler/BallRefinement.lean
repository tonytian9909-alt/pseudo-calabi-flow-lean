module

public import Kahler.Rechart
public import Kahler.MetricBallNorm
import Mathlib.Tactic.Linarith

/-! # Finite charts with inner radius one and outer radius two

A chart centred at each point is translated and rescaled by a single
positive real number. Compactness is applied only after shrinking to the
open unit balls. The finite chart system depends on the initial cover,
independently of all potentials, metrics and subsequent estimates.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Metric
open scoped ContDiff Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)
local notation "W" => (ι → ℂ)

theorem exists_chart_scale (x : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ closedBall (0 : W) 2,
      a.point x + (r : ℂ) • y ∈ (a.e (a.index x)).source := by
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp
    ((a.e _).open_source.mem_nhds (a.point_mem x))
  refine ⟨R/4, by positivity, fun y hy => inside ?_⟩
  rw [mem_ball, dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (by positivity : 0 ≤ R / 4)]
  have cap : ‖y‖ ≤ 2 := mem_closedBall_zero_iff.mp hy
  nlinarith [mul_le_mul_of_nonneg_left cap hR.le]

def chartScale (x : M) := (a.exists_chart_scale x).choose

theorem chartScale_pos (x : M) : 0 < a.chartScale x := (a.exists_chart_scale x).choose_spec.1

def centerMap (x : M) : W ≃ₜ W where
  toFun y := a.point x + (a.chartScale x : ℂ) • y
  invFun z := (a.chartScale x : ℂ)⁻¹ • (z - a.point x)
  left_inv y := by
    have ne : (a.chartScale x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a.chartScale_pos x).ne'
    simp only [add_sub_cancel_left, inv_smul_smul₀ ne]
  right_inv z := by
    have ne : (a.chartScale x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a.chartScale_pos x).ne'
    simp only [smul_inv_smul₀ ne, add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem centerMap_zero (x : M) : a.centerMap x 0 = a.point x := by
  change a.point x + (a.chartScale x : ℂ) • (0 : W) = _
  rw [smul_zero,add_zero]

theorem centerMap_inside (x : M) :
    MapsTo (a.centerMap x) (closedBall 0 2) (a.e (a.index x)).source :=
  fun _ hy => (a.exists_chart_scale x).choose_spec.2 _ hy

def centeredChart (x : M) := (a.centerMap x).transOpenPartialHomeomorph (a.e (a.index x))

private theorem centeredChart_inside (x : M) :
    ball (0 : W) 1 ⊆ (a.centeredChart x).source :=
  fun _ hy => a.centerMap_inside x
    (closedBall_subset_closedBall one_le_two (ball_subset_closedBall hy))

variable [CompactSpace M]

theorem finite_inner_cover :
    ∃ s : Finset M, ∀ x, ∃ i : s, ∃ y ∈ ball (0 : W) 1, a.centeredChart i.val y = x := by
  let U (x) := a.centeredChart x '' ball 0 1
  have op (x) : IsOpen (U x) :=
    (a.centeredChart x).isOpen_image_of_subset_source isOpen_ball (a.centeredChart_inside x)
  have cover : univ ⊆ ⋃ x, U x := by
    intro x _
    refine mem_iUnion.mpr ⟨x,0,mem_ball_self one_pos,?_⟩
    change a.e (a.index x) (a.centerMap x 0) = x
    rw [a.centerMap_zero,a.point_eq]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  refine ⟨s,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

def ballCenters : Finset M := a.finite_inner_cover.choose

def ballRechart : a.Rechart ↥(a.ballCenters) where
  old i := a.index i.val
  change i := a.centerMap i.val
  hol i := by
    change ContDiff ℂ ∞ (fun z : W => a.point i.val + (a.chartScale i.val : ℂ) • z)
    fun_prop
  inv i := by
    change ContDiff ℂ ∞ (fun z => (a.chartScale i.val : ℂ)⁻¹ • (z - a.point i.val))
    fun_prop
  covers x := by
    obtain ⟨i,y,hy,rfl⟩ := a.finite_inner_cover.choose_spec x
    exact ⟨i,(a.centeredChart i.val).map_source (a.centeredChart_inside i.val hy)⟩

def ballRefinement : ComplexCover ι ↥(a.ballCenters) M := a.ballRechart.atlas

theorem ballRefinement_inside (i : a.ballCenters) :
    closedBall 0 2 ⊆ (a.ballRefinement.e i).source :=
  fun _ hy => a.centerMap_inside i.val hy

theorem ballRefinement_unit : a.ballRefinement.UnitAtlas where
  inside i := (closedBall_subset_closedBall one_le_two).trans (a.ballRefinement_inside i)
  cover := a.finite_inner_cover.choose_spec

variable {a}

theorem SmoothScalar.onBalls {φ : M → ℝ} (hf : a.SmoothScalar φ) :
    a.ballRefinement.SmoothScalar φ := a.ballRechart.smooth hf

namespace Potential
variable [DecidableEq ι] {b u : a.Potential}

def onBalls (b : a.Potential) : a.ballRefinement.Potential := a.ballRechart.pull b

theorem Smooth.onBalls (hb : b.Smooth) : b.onBalls.Smooth := a.ballRechart.pull_smooth hb

theorem Represents.onBalls {φ : M → ℝ} (h : b.Represents u φ) :
    b.onBalls.Represents u.onBalls φ := a.ballRechart.represents h

theorem onBalls_ratio (b u : a.Potential) : b.onBalls.ratio u.onBalls = b.ratio u :=
  a.ballRechart.ratio b u

end Potential
end Kahler.ComplexCover
