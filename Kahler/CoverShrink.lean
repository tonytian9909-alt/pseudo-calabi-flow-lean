module

public import Kahler.CoverCompatibility
public import Kahler.CoverResolvent
public import Kahler.FormPotential
import Kahler.TranslationSmooth
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.ShrinkingLemma

/-! # Shrinking a finite complex cover without changing coordinates

The smaller open chart targets still cover the space and have closures
inside the original targets. The coordinate maps and their inverses are
unchanged as functions. The selected chart at a point may change, so
traces, contractions and volumes are compared using the transition laws.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Filter MeasureTheory MatrixCalculus
open scoped ContDiff Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]

structure Shrink (a : ComplexCover ι κ M) where
  domain : κ → Set M
  isOpen : ∀ i, IsOpen (domain i)
  covers : ∀ x, ∃ i, x ∈ domain i
  inside : ∀ i, closure (domain i) ⊆ (a.e i).target

theorem exists_shrink (a : ComplexCover ι κ M) [Finite κ] [NormalSpace M] :
    Nonempty a.Shrink := by
  obtain ⟨U,cov,op,sub⟩ := exists_iUnion_eq_closure_subset
    (fun i => (a.e i).open_target) (fun _ => Set.toFinite _)
    (eq_univ_of_forall fun x => mem_iUnion.mpr (a.covers x))
  exact ⟨⟨U,op,fun x => mem_iUnion.mp (cov.symm ▸ mem_univ x),sub⟩⟩

def shrink (a : ComplexCover ι κ M) [Finite κ] [NormalSpace M] : a.Shrink :=
  Classical.choice a.exists_shrink

namespace Shrink
variable {a : ComplexCover ι κ M} (r : a.Shrink)
  {i : κ} {x : M} {y : ι → ℂ} {v : M → ℝ}

def atlas : ComplexCover ι κ M where
  e i := ((a.e i).symm.restrOpen (r.domain i) (r.isOpen i)).symm
  covers x := by
    obtain ⟨i,hi⟩ := r.covers x
    exact ⟨i,r.inside i (subset_closure hi),hi⟩
  transition i j y hi hj := a.transition i j y hi.1 hj.1

theorem apply (i : κ) (y : ι → ℂ) : r.atlas.e i y = a.e i y := rfl

theorem symm_apply (i : κ) (x : M) : (r.atlas.e i).symm x = (a.e i).symm x := rfl

theorem tr (i j : κ) : r.atlas.tr i j = a.tr i j := rfl

theorem mem (hy : y ∈ (r.atlas.e i).source) : y ∈ (a.e i).source := hy.1

theorem target (hx : x ∈ (r.atlas.e i).target) : x ∈ (a.e i).target := hx.1

theorem target_eq (i : κ) : (r.atlas.e i).target = r.domain i :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨r.inside i (subset_closure h), h⟩⟩

theorem closure_target (i : κ) : closure (r.atlas.e i).target ⊆ (a.e i).target := by
  rw [r.target_eq]
  exact r.inside i

/-- Compactness of the base puts the smaller source strictly inside
the original chart, even if the original source was unbounded. -/
theorem compact_source [CompactSpace M] (i : κ) :
    IsCompact (closure (r.atlas.e i).source) ∧ closure (r.atlas.e i).source ⊆ (a.e i).source := by
  have c := (isClosed_closure (s := (r.atlas.e i).target)).isCompact
  have k := c.image_of_continuousOn ((a.e i).continuousOn_symm.mono (r.closure_target i))
  have sub : closure (r.atlas.e i).source ⊆ (a.e i).symm '' closure (r.atlas.e i).target := by
    apply closure_minimal _ k.isClosed
    intro y hy
    exact ⟨r.atlas.e i y, subset_closure ((r.atlas.e i).map_source hy), (r.atlas.e i).left_inv hy⟩
  exact ⟨k.of_isClosed_subset isClosed_closure sub,
    sub.trans (image_subset_iff.mpr fun _ hx => (a.e i).map_target (r.closure_target i hx))⟩

/-- One compact-open neighbourhood works simultaneously in all the
charts, including the boundary of every smaller target. -/
theorem eventually_mapsTo [CompactSpace M] [Finite κ] :
    ∀ᶠ f : C(M,M) in 𝓝 (ContinuousMap.id M), ∀ i,
      MapsTo f (closure (r.atlas.e i).target) (a.e i).target :=
  eventually_all.mpr fun i => ContinuousMap.eventually_mapsTo (f := ContinuousMap.id M)
    (isClosed_closure (s := (r.atlas.e i).target)).isCompact (a.e i).open_target (r.closure_target i)

theorem aut₀_eventually_mapsTo [CompactSpace M] [T2Space M] [Finite κ] :
    ∀ᶠ g : a.Aut₀ in 𝓝 1, ∀ i,
      MapsTo (fun x => g • x) (closure (r.atlas.e i).target) (a.e i).target :=
  (a.aut₀_embedding.continuous.tendsto 1).eventually r.eventually_mapsTo

theorem compatible : a.Compatible r.atlas where
  forward {i j y} hi hj := (a.transition i j y hi hj.1).differentiableAt (by simp)
  backward {i j y} hi hj := (a.transition i j y hi.1 hj).differentiableAt (by simp)

theorem regular_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {k : ℕ∞ω} (hk : k ≤ ∞) :
    (∀ i, ContDiffOn ℝ k (f ∘ r.atlas.e i) (r.atlas.e i).source) ↔
    (∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source) := by
  refine ⟨fun h i y hy => ?_,fun h i => (h i).mono fun _ hz => r.mem hz⟩
  obtain ⟨j,hj⟩ := r.atlas.covers (a.e i y)
  have d := (h j).contDiffAt ((r.atlas.e j).open_source.mem_nhds ((r.atlas.e j).map_target hj))
  have ht := (tr_smooth hy (r.target hj)).of_le hk
  refine ((d.comp y ht).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [a.tr_local hy (r.target hj)] with z hz
  exact congrArg f hz.symm

theorem twice (hv : a.Twice v) : r.atlas.Twice v :=
  fun i => (hv i).mono fun _ hy => r.mem hy

theorem smoothScalar (hv : a.SmoothScalar v) : r.atlas.SmoothScalar v :=
  fun i => (hv i).mono fun _ hy => r.mem hy

theorem twice_iff : r.atlas.Twice v ↔ a.Twice v :=
  r.regular_iff (by simp)

theorem smoothScalar_iff : r.atlas.SmoothScalar v ↔ a.SmoothScalar v :=
  r.regular_iff le_rfl

variable [DecidableEq ι]

def pull (b : a.Potential) : r.atlas.Potential where
  v := b.v
  smooth i := (b.smooth i).mono fun _ hy => r.mem hy
  positive i y hy := b.positive i y (r.mem hy)
  gauge i j y hi hj := b.gauge i j y (r.mem hi) (r.target hj)

theorem smooth {b : a.Potential} (hb : b.Smooth) : (r.pull b).Smooth :=
  fun i => (hb i).mono fun _ hy => r.mem hy

theorem metric (b : a.Potential) (i : κ) (y : ι → ℂ) :
    (r.pull b).metric i y = b.metric i y := rfl

def pullForm (T : a.Form) : r.atlas.Form where
  coeff := T.coeff
  cont i := (T.cont i).mono fun _ hy => r.mem hy
  herm i y hy := T.herm i y (r.mem hy)
  change hi hj := T.change (r.mem hi) (r.target hj)

theorem coeff (T : a.Form) (i : κ) (y : ι → ℂ) :
    (r.pullForm T).coeff i y = T.coeff i y := rfl

theorem localGram {T : a.Form} (h : a.LocalGram T.coeff) :
    r.atlas.LocalGram (r.pullForm T).coeff := by
  intro i y hy
  obtain ⟨U,f,op,m,_,s,e⟩ := h i y (r.mem hy)
  exact ⟨U ∩ (r.atlas.e i).source, f, op.inter (r.atlas.e i).open_source, ⟨m,hy⟩,
    inter_subset_right, s.mono inter_subset_left, e.mono inter_subset_left⟩

/-- Every point of a discarded part is still in a retained chart.
The matrix identity there determines the one on the original chart. -/
theorem coeff_eq {S T : a.Form}
    (h : ∀ i y, y ∈ (r.atlas.e i).source → (r.pullForm S).coeff i y = (r.pullForm T).coeff i y)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) : S.coeff i y = T.coeff i y := by
  obtain ⟨j,hj⟩ := r.atlas.covers (a.e i y)
  have e : S.coeff j (a.tr i j y) = T.coeff j (a.tr i j y) :=
    h j _ ((r.atlas.e j).map_target hj)
  rw [S.change hy (r.target hj), T.change hy (r.target hj), e]

theorem hessian_eq (hv : a.Twice v) (T : a.Form)
    (h : ∀ i y, y ∈ (r.atlas.e i).source → r.atlas.hessian v i y = (r.pullForm T).coeff i y) :
    ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y :=
  r.coeff_eq (S := Form.hess v hv) (T := T) h

variable (b : a.Potential)

theorem contraction (T S : a.Form) :
    (r.pullForm T).contraction (r.pullForm S) (r.pull b) = T.contraction S b := by
  funext x
  have hy := r.atlas.point_mem x
  rw [← r.atlas.point_eq x, (r.pullForm T).contraction_chart _ _ hy, r.apply,
    T.contraction_chart S b (r.mem hy)]
  rfl

theorem formTrace (T : a.Form) :
    (r.pull b).formTrace (r.pullForm T) = b.formTrace T := by
  funext x
  have hy := r.mem (r.atlas.point_mem x)
  have hj : a.e (r.atlas.index x) (r.atlas.point x) ∈ (a.e (a.index x)).target := by
    rw [← r.apply, r.atlas.point_eq]
    exact a.mem x
  have e : a.tr (r.atlas.index x) (a.index x) (r.atlas.point x) = a.point x :=
    congrArg (a.e (a.index x)).symm (r.atlas.point_eq x)
  have t := relative_trace_change (a.tr_unit hy hj) (b.congruence hy hj) (T.change hy hj)
  rw [e] at t
  exact congrArg Complex.re t

theorem laplacian (hv : a.Twice v) : (r.pull b).laplacian v = b.laplacian v :=
  r.formTrace b (Form.hess v hv)

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Shrinking restricts the chart measure, not the global volume. -/
theorem volume [Countable κ] : (r.pull b).volume ν = b.volume ν := by
  refine ((r.pull b).volume_unique ν fun i => ?_).symm
  ext s hs
  rw [Measure.restrict_apply hs,
    b.volume_apply ν i (hs.inter (r.atlas.e i).open_target.measurableSet)
      (fun _ h => r.target h.2), chartMeasure_apply ν _ _ hs]
  have e : (a.e i).source ∩ a.e i ⁻¹' (s ∩ (r.atlas.e i).target) =
      (r.atlas.e i).source ∩ r.atlas.e i ⁻¹' s := by
    exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨r.mem h.1,h.2,(r.atlas.e i).map_source h.1⟩⟩
  rw [e]
  rfl

theorem probability [Fintype κ] : (r.pull b).probability ν = b.probability ν := by
  rw [Potential.probability, Potential.probability, r.volume]

end Shrink
end Kahler.ComplexCover
