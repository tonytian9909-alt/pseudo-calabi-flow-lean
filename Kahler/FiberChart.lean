module

public import Kahler.PlaneSplit
public import Kahler.ChartSetVolume
public import Kahler.SmoothPotential
import Kahler.WeakDirectionalTest
import Kahler.PotentialPatch

/-! # Compactly supported tests in product coordinates

The first complex coordinate is the fiber. Both directions of the
measure comparison use the same chart and the same volume unit.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

variable {m : ℕ} {κ X : Type*} [MetricSpace X]
local notation "W" => (Fin (m+1) → ℂ)
local notation "P" => ((Fin m → ℂ) × ℂ)
variable (a : ComplexCover (Fin (m+1)) κ X) (i : κ)

def planeParam : OpenPartialHomeomorph P X :=
  (planeSplit m).symm.toHomeomorph.transOpenPartialHomeomorph (a.e i)

def planeDomain (D : Set X) : Set P :=
  (a.planeParam i).source ∩ a.planeParam i ⁻¹' D

def planeTest (χ : X → ℝ) : P → ℝ :=
  (a.planeParam i).source.indicator (χ ∘ a.planeParam i)

variable {a i} {D : Set X} {χ : X → ℝ}

theorem planeDomain_open (op : IsOpen D) : IsOpen (a.planeDomain i D) :=
  (a.planeParam i).continuousOn.isOpen_inter_preimage (a.planeParam i).open_source op

theorem planeDomain_coord (sub : D ⊆ (a.e i).target) {x : X} (hx : x ∈ D) :
    (a.planeParam i).symm x ∈ a.planeDomain i D := by
  have h : x ∈ (a.planeParam i).target := sub hx
  exact ⟨(a.planeParam i).map_target h,by rw [mem_preimage,(a.planeParam i).right_inv h]; exact hx⟩

theorem planeTest_coord {x : X} (h : x ∈ (a.e i).target) :
    a.planeTest i χ ((a.planeParam i).symm x) = χ x := by
  have ht : x ∈ (a.planeParam i).target := h
  rw [planeTest,indicator_of_mem ((a.planeParam i).map_target ht),
    Function.comp_apply,(a.planeParam i).right_inv ht]

theorem planeTest_nonneg (h : ∀ x, 0 ≤ χ x) (z : P) : 0 ≤ a.planeTest i χ z :=
  indicator_nonneg (fun _ _ => h _) _

theorem planeTest_regular [CompactSpace X] (sm : a.SmoothScalar χ)
    (supp : tsupport χ ⊆ D) (sub : D ⊆ (a.e i).target) :
    ContDiff ℝ ∞ (a.planeTest i χ) ∧ HasCompactSupport (a.planeTest i χ) ∧
      tsupport (a.planeTest i χ) ⊆ a.planeDomain i D := by
  let e := a.planeParam i
  have inside : tsupport χ ⊆ e.target := supp.trans sub
  obtain ⟨hc,inc⟩ := Cutoff.in_coordinates e (HasCompactSupport.of_compactSpace _) inside
  refine ⟨contDiff_of_tsupport_subset e.open_source ?_ inc,hc,?_⟩
  · have lin : ContDiff ℝ ∞ (planeSplit m).symm :=
      ((planeSplit m).symm.contDiff (n := ∞)).restrict_scalars ℝ
    exact ((sm i).comp lin.contDiffOn (fun _ hz => hz)).congr eqOn_indicator
  intro z hz
  have src : z ∈ e.source := inc hz
  refine ⟨src,supp ?_⟩
  by_contra out
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  have ev := (notMem_tsupport_iff_eventuallyEq.mp out).comp_tendsto (e.continuousAt src).tendsto
  filter_upwards [e.open_source.mem_nhds src,ev] with w hw eq
  exact (indicator_of_mem hw _).trans eq

variable {U : Set (Fin (m+1) → ℂ)}

theorem planeDomain_inside (src : U ⊆ (a.e i).source) (inc : D ⊆ a.e i '' U)
    {z : P} (hz : z ∈ a.planeDomain i D) : (planeSplit m).symm z ∈ U := by
  have mem : a.e i ((planeSplit m).symm z) ∈ a.e i '' U := inc hz.2
  have inChart : (planeSplit m).symm z ∈ (a.e i).source := hz.1
  exact (a.e i).injOn.mem_image_iff src inChart |>.mp mem

theorem planeDomain_compact {z : W} {s : ℝ} (src : ball z s ⊆ (a.e i).source)
    (inc : D ⊆ a.e i '' ball z s) : IsCompact (closure (a.planeDomain i D)) := by
  have hc := (isCompact_closedBall z s).image (planeSplit m).continuous
  have le : a.planeDomain i D ⊆ (planeSplit m) '' closedBall z s :=
    fun y hy => ⟨_,ball_subset_closedBall (planeDomain_inside src inc hy),
      (planeSplit m).apply_symm_apply y⟩
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal le hc.isClosed)

variable [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X] [Nonempty X]
  {c : ℝ}
local notation "ν₀" => (MeasureTheory.volume : Measure W)
local notation "λₚ" => ((volume.prod volume) : Measure P)

/-- Both comparisons use the reference mass V of the same chart.
When applied to nested sets the two factors multiply to c². -/
theorem Potential.plane_set_volume (b : a.Potential) (hc : 0 < c) (op : IsOpen U)
    (src : U ⊆ (a.e i).source)
    (bounds : ∀ z ∈ U, 1 ≤ c * b.density i z ∧ b.density i z ≤ c)
    (inc : D ⊆ a.e i '' U) {s : Set P} (hs : MeasurableSet s) (sub : s ⊆ a.planeDomain i D) :
    λₚ.real s ≤ (c * b.referenceMass ν₀) * (b.probability ν₀).real (a.planeParam i '' s) ∧
      (b.probability ν₀).real (a.planeParam i '' s) ≤ (c / b.referenceMass ν₀) * λₚ.real s := by
  have inside : (planeSplit m) ⁻¹' s ⊆ U := by
    intro z hz
    exact (planeSplit m).symm_apply_apply z ▸
      planeDomain_inside src inc (sub (show planeSplit m z ∈ s from hz))
  have eq : a.e i '' ((planeSplit m) ⁻¹' s) = a.planeParam i '' s := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨planeSplit m z,hz,congrArg (a.e i) ((planeSplit m).symm_apply_apply z)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(planeSplit m).symm z,by simpa only [mem_preimage,
        ContinuousLinearEquiv.apply_symm_apply] using hz,rfl⟩
  have test := b.chart_set_volume ν₀ hc op src bounds _
    (hs.preimage (planeSplit m).continuous.measurable) inside
  rw [eq,(measurePreserving_planeSplit m).measureReal_preimage hs.nullMeasurableSet] at test
  exact test

end Kahler.ComplexCover
