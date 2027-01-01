module

public import Kahler.ChartTransition

/-! # Building an integration atlas from open coordinate patches

The same holomorphic map determines the change of both metric matrices
and all scalar tests. A single pluriharmonic correction suffices because
the two potential differences represent the same scalar. Support inside
the chart gives compactness after extension by zero in coordinates.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set Filter ComplexHessian PotentialChart RealFlux
open scoped Topology

variable {M E V ι κ : Type*} [TopologicalSpace M] {χ : M → ℝ}

/-- No regularity at the boundary of the coordinate domain is required. -/
theorem Cutoff.in_coordinates [TopologicalSpace V] [T2Space V] (e : OpenPartialHomeomorph V M)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target) :
    HasCompactSupport (e.source.indicator (χ ∘ e)) ∧
    tsupport (e.source.indicator (χ ∘ e)) ⊆ e.source := by
  have hk := hc.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hs)
  have h : tsupport (e.source.indicator (χ ∘ e)) ⊆ e.symm '' tsupport χ := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    rw [Function.mem_support] at hy
    have h' : y ∈ e.source := by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    rw [indicator_of_mem h'] at hy
    exact ⟨e y, subset_tsupport _ (Function.mem_support.mpr hy), e.left_inv h'⟩
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) h, h.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_target (hs hx)

/-- The coordinate data contain neither a choice of normal frame nor
any integral identity. -/
structure PotentialPatch (ι V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : M → ℝ) where
  e : OpenPartialHomeomorph V M
  X : ι → V
  Y : ι → V
  u : V → ℝ
  b : V → ℝ
  smooth : ContDiffOn ℝ 4 u e.source
  baseSmooth : ContDiffOn ℝ 4 b e.source
  support : tsupport χ ⊆ e.target
  cutoff : ContDiffOn ℝ 1 (χ ∘ e) e.source

namespace PotentialPatch
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : M → NormalPair ι E} {q : M → E → M} (c : PotentialPatch ι V χ)

/-- The common differential and the gauge of the base potential. -/
structure Overlap (s : M → NormalPair ι E) (q : M → E → M) (y : V) where
  φ : V → E
  center : φ y = (s (c.e y)).x
  local_eq : ⇑c.e =ᶠ[𝓝 y] q (c.e y) ∘ φ
  hol : HolomorphicChange (s (c.e y)).X (s (c.e y)).Y c.X c.Y φ y
  unit : IsUnit (hol.jac y).det
  same : complexify c.u - complexify c.b =ᶠ[𝓝 y] (s (c.e y)).phi ∘ φ
  gauge : gram c.X c.Y (complexify c.b - (s (c.e y)).b ∘ φ) y = 0

variable {c} {y : V}

def Overlap.change (o : c.Overlap s q y) (hy : y ∈ c.e.source) :
    let a := s (c.e y)
    MetricChange (a.g a.x) (a.g₀ a.x) (gram c.X c.Y (complexify c.u) y)
      (gram c.X c.Y (complexify c.b) y) := by
  let a := s (c.e y)
  have hu : ContDiffAt ℝ 2 a.u (o.φ y) := o.center.symm ▸ a.smooth.of_le (by norm_num)
  have hb : ContDiffAt ℝ 2 a.b (o.φ y) := o.center.symm ▸ a.baseSmooth.of_le (by norm_num)
  let h := o.hol.metricChange_of_difference o.unit hu hb
    (((smooth_complexify c.smooth).contDiffAt (c.e.open_source.mem_nhds hy)).of_le (by norm_num))
    (((smooth_complexify c.baseSmooth).contDiffAt (c.e.open_source.mem_nhds hy)).of_le
      (by norm_num)) o.same o.gauge
  exact ⟨o.hol.jac y, o.unit, by rw [← o.center]; exact h.metric,
    by rw [← o.center]; exact h.background⟩

variable [MeasurableSpace M] [MeasurableSpace V] {μ : Measure M} {ν : Measure V}
  (c : PotentialPatch ι V χ)

def Volume (μ : Measure M) (ν : Measure V) : Prop :=
  μ.restrict c.e.target = ((ν.restrict c.e.source).withDensity fun y =>
    ENNReal.ofReal (gram c.X c.Y (complexify c.u) y).det.re).map c.e

variable [CompactSpace M]

def chart (o : ∀ y ∈ c.e.source, c.Overlap s q y) (h : c.Volume μ ν) :
    PotentialChart μ ν s χ where
  U := c.e.source
  isOpen := c.e.open_source
  region := c.e.target
  param := c.e
  cont := c.e.continuousOn
  X := c.X
  Y := c.Y
  moving := c.u
  base := c.b
  smooth := c.smooth
  baseSmooth := c.baseSmooth
  change y hy := (o y hy).change hy
  volume := h
  outside x hx := by
    by_contra hn
    exact hx (c.support (subset_tsupport _ (Function.mem_support.mpr hn)))
  cutoff := c.cutoff
  compact := (Cutoff.in_coordinates c.e (HasCompactSupport.of_compactSpace _) c.support).1
  interior := (Cutoff.in_coordinates c.e (HasCompactSupport.of_compactSpace _) c.support).2

variable [Fintype κ] {w : κ → M → ℝ} (d : ∀ i, PotentialPatch ι V (w i))
  (o : ∀ i y, y ∈ (d i).e.source → (d i).Overlap s q y)
  (hv : ∀ i, (d i).Volume μ ν) (hc : ∀ i, Continuous (w i)) (one : ∀ x, ∑ i, w i x = 1)

def atlas : PotentialAtlas κ μ ν s := ⟨w, fun i => (d i).chart (o i) (hv i), hc, one⟩

def transitions : (atlas d o hv hc one).Transitions q :=
  fun i y hy => let p := o i y hy
    ⟨p.φ, p.center, p.local_eq, p.hol, rfl⟩

theorem cutoffs (cont : ∀ x, ContinuousAt (q x) (s x).x)
    (diff : ∀ i x, DifferentiableAt ℝ (w i ∘ q x) (s x).x) :
    (atlas d o hv hc one).Cutoffs q :=
  (transitions d o hv hc one).cutoffs cont diff (fun i => (d i).support)
    fun i => Cutoff.Sections.of_openPartialHomeomorph (d i).e (d i).support

end PotentialPatch
end Kahler
