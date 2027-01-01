module

public import Kahler.NormalCover
public import Kahler.CoverVolume
public import Kahler.PotentialPatch
public import Kahler.ManifoldCover

/-! # An integration atlas built from two positive local potentials

The partition is independent of the potentials and can be reused at
every time. The patch overlaps, normal frames and volumes are derived.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter MeasureTheory ComplexCoordinates MatrixCalculus
open PotentialChart (complexify)
open scoped Topology Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}

structure Partition [Fintype κ] (a : ComplexCover ι κ M) where
  w : κ → M → ℝ
  continuous : ∀ i, Continuous (w i)
  one : ∀ x, ∑ i, w i x = 1
  support : ∀ i, tsupport (w i) ⊆ (a.e i).target
  cutoff : ∀ i j, ContDiffOn ℝ 1 (w i ∘ a.e j) (a.e j).source

def partition (ι M : Type*) [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
    [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M] [T2Space M] :
    (of_manifold ι M).Partition :=
  let p := manifoldPartition ι M
  ⟨p.w, p.continuous, p.one, p.support, fun i j =>
    (((p.smooth i).comp_contMDiffOn (of_manifold_smooth ι M j)).contDiffOn).of_le (by simp)⟩

namespace Potential
variable [DecidableEq ι] (b u : a.Potential)

theorem frame_F (x : M) :
    (b.frame u x).F =ᶠ[𝓝 0] complexify (b.ratio u ∘ b.param u x) := by
  let c := b.coordinates u x
  have h : (b.frame u x).F =ᶠ[𝓝 0]
      (logDet (u.metric (a.index x)) - logDet (b.metric (a.index x))) ∘ c.map :=
    F_pullback (r := b.frame u x) (f := c.map) (b := b.localPotential (a.index x))
      (u := u.localPotential (a.index x)) rfl rfl (c.coord.smooth_at.of_le (by norm_num))
      ((b.smooth_at (b.param_mem u x).self_of_nhds).of_le (by norm_num))
      ((u.smooth_at (b.param_mem u x).self_of_nhds).of_le (by norm_num))
      EventuallyEq.rfl EventuallyEq.rfl
  filter_upwards [h, b.param_mem u x] with z hz hm
  exact hz.trans (b.ofReal_ratio u hm).symm

theorem F_eq (x : M) : (b.frame u x).F 0 = (b.ratio u x : ℂ) := by
  simpa only [complexify, Function.comp_apply, param_center] using (b.frame_F u x).eq_of_nhds

variable {b u} {φ : M → ℝ}

theorem Represents.phi_eq (h : b.Represents u φ) (x : M) :
    (b.frame u x).phi 0 = (φ x : ℂ) := by
  simpa only [complexify, Function.comp_apply, param_center] using (h.phi x).eq_of_nhds

variable [Fintype κ] (b u) (p : a.Partition)

def patch (i : κ) : PotentialPatch ι (ι → ℂ) (p.w i) where
  e := a.e i
  X := X
  Y := Y
  u := u.v i
  b := b.v i
  smooth := u.smooth i
  baseSmooth := b.smooth i
  support := p.support i
  cutoff := p.cutoff i i

namespace Represents
variable {b u} (h : b.Represents u φ)

def overlap (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    (b.patch u p i).Overlap (b.frame u) (b.param u) y where
  φ := b.toNormal u i y
  center := b.toNormal_center u i y
  local_eq := b.toNormal_local u hy
  hol := hol ((b.toNormal_smooth u hy).of_le (by norm_num))
  unit := b.toNormal_unit u hy
  same := h.toNormal_same hy
  gauge := b.toNormal_gauge u hy

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def atlas : PotentialAtlas κ (u.volume ν) ν (b.frame u) :=
  PotentialPatch.atlas (b.patch u p) (h.overlap p) (u.volume_chart ν) p.continuous p.one

def transitions : (h.atlas p ν).Transitions (b.param u) :=
  PotentialPatch.transitions (b.patch u p) (h.overlap p) (u.volume_chart ν) p.continuous p.one

theorem cutoffs : (h.atlas p ν).Cutoffs (b.param u) :=
  PotentialPatch.cutoffs (b.patch u p) (h.overlap p) (u.volume_chart ν) p.continuous p.one
    (b.param_cont u) (fun i => b.param_diff u (p.cutoff i))

end Represents
end Potential
end Kahler.ComplexCover
