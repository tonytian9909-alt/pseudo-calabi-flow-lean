module

public import Kahler.ChartLaplacian
public import Kahler.LinearizedTest
public import Kahler.SmoothPotential
import Kahler.OrbitSmooth
import Kahler.CoverLog
import Kahler.CoverPartition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Smooth approximation for finitely many Kähler Laplacians

Multiply the C² function by a C² partition *before* smoothing.
Each piece can be mollified in its own coordinates and extended by
zero. No derivatives of the partition occur after mollification.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

section
variable [TopologicalSpace M] {a : ComplexCover ι κ M}

theorem Potential.localLap_eq (u : a.Potential) {i : κ} {y : ι → ℂ} {v : M → ℝ}
    {f : (ι → ℂ) → ℝ} (hv : a.Twice v) (hy : y ∈ (a.e i).source)
    (eq : f =ᶠ[𝓝 y] v ∘ a.e i) : u.localLap i f y = u.laplacian v (a.e i y) := by
  have e : complexify f =ᶠ[𝓝 y] complexify (v ∘ a.e i) :=
    eq.mono fun _ h => congrArg Complex.ofReal h
  rw [Potential.localLap, gram_congr X Y e, u.laplacian_chart hv hy]

theorem Potential.laplacian_sum (u : a.Potential) {I : Type*} (s : Finset I)
    {f : I → M → ℝ} (hf : ∀ i, a.Twice (f i)) (x : M) :
    u.laplacian (∑ i ∈ s, f i) x = ∑ i ∈ s, u.laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : a.Twice (fun _ => 0) := fun _ => contDiffOn_const
    simpa only [Finset.sum_empty,zero_mul,add_zero] using! u.laplacian_linear h h 0 0 x
  | @insert i s hi ih =>
    have h : a.Twice (∑ j ∈ s, f j) := a.Test.sum_mem fun j _ => hf j
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa only [one_mul] using! u.laplacian_linear (hf i) h 1 1 x

end

variable [MetricSpace M] [CompactSpace M] (a : ComplexCover ι κ M)
  {J : Type*} [Fintype J] (gs : J → a.Potential)

omit [DecidableEq ι] [CompactSpace M] in
/-- A compactly supported smooth scalar on one coordinate patch extends
smoothly through the boundary and in every chart of the complex atlas. -/
theorem smoothScalar_indicator {i : κ} {G : (ι → ℂ) → ℝ} (hg : ContDiff ℝ ∞ G)
    (hk : HasCompactSupport G) (hs : tsupport G ⊆ (a.e i).source) :
    a.SmoothScalar ((a.e i).target.indicator (G ∘ (a.e i).symm)) := by
  let e := a.e i
  let f := e.target.indicator (G ∘ e.symm)
  have inc : tsupport f ⊆ e.target := (Cutoff.in_coordinates e.symm hk hs).2
  intro j
  refine (a.e j).open_source.contDiffOn_iff.mpr fun z hz => ?_
  by_cases hi : a.e j z ∈ e.target
  · have loc : f ∘ e =ᶠ[𝓝 (e.symm (a.e j z))] G := by
      filter_upwards [e.open_source.mem_nhds (e.map_target hi)] with y hy
      simp only [f,Function.comp_apply,indicator_of_mem (e.map_source hy),e.left_inv hy]
    exact smoothAt_of_chart (a := a) (i := i) (f := f) (e.map_target hi)
      (hg.contDiffAt.congr_of_eventuallyEq loc) j z hz (e.right_inv hi).symm
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp (mt (@inc _) hi)).comp_tendsto
        ((a.e j).continuousAt hz).tendsto)

/-- One compactly supported summand of the partition of the test. -/
theorem approximate_laplacians_in_chart_smooth {i : κ} {v : M → ℝ} (hv : a.Twice v)
    (sub : tsupport v ⊆ (a.e i).target) {ε : ℝ} (he : 0 < ε) :
    ∃ f : M → ℝ, a.SmoothScalar f ∧ ∀ x, |f x - v x| ≤ ε ∧
      ∀ j, |(gs j).laplacian f x - (gs j).laplacian v x| ≤ ε := by
  let e := a.e i
  let F := e.source.indicator (v ∘ e)
  obtain ⟨hc,hi⟩ := Cutoff.in_coordinates e (HasCompactSupport.of_compactSpace _) sub
  have germ (y : ι → ℂ) (hy : y ∈ e.source) : F =ᶠ[𝓝 y] v ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz using indicator_of_mem hz _
  have hf : ContDiff ℝ 2 F := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ e.source
    · exact ((hv i).contDiffAt (e.open_source.mem_nhds hy)).congr_of_eventuallyEq (germ y hy)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hi _) hy))
  obtain ⟨G,hg,hk,hsub,near⟩ := approximate_chart_laplacians gs i hf hc hi he
  let f := e.target.indicator (G ∘ e.symm)
  have reg : a.SmoothScalar f := a.smoothScalar_indicator hg hk hsub
  have h₂ : a.Twice f := fun j => (reg j).of_le (by simp)
  refine ⟨f,reg,?_⟩
  intro x
  by_cases hx : x ∈ e.target
  · let y := e.symm x
    have hy : y ∈ e.source := e.map_target hx
    have ey : a.e i y = x := e.right_inv hx
    have eg : G =ᶠ[𝓝 y] f ∘ e := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz
      simp only [f,Function.comp_apply,indicator_of_mem (e.map_source hz),e.left_inv hz]
    have bound := near y
    rw [eg.eq_of_nhds,(germ y hy).eq_of_nhds,Function.comp_apply,Function.comp_apply,
      show e y = x from ey] at bound
    refine ⟨bound.1,fun j => ?_⟩
    have est := bound.2 j
    rwa [(gs j).localLap_eq h₂ hy eg, (gs j).localLap_eq hv hy (germ y hy),ey] at est
  · have inc : tsupport f ⊆ e.target := (Cutoff.in_coordinates e.symm hk hsub).2
    have eq : f =ᶠ[𝓝 x] v := (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc _) hx)).trans
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub _) hx)).symm
    exact ⟨by rw [eq.eq_of_nhds,sub_self,abs_zero]; exact he.le, fun j => by
      rw [(gs j).laplacian_congr eq,sub_self,abs_zero]; exact he.le⟩

theorem approximate_laplacians_in_chart {i : κ} {v : M → ℝ} (hv : a.Twice v)
    (sub : tsupport v ⊆ (a.e i).target) {ε : ℝ} (he : 0 < ε) :
    ∃ f : a.Test4, ∀ x, |f.val x - v x| ≤ ε ∧
      ∀ j, |(gs j).laplacian f.val x - (gs j).laplacian v x| ≤ ε := by
  obtain ⟨f,hf,h⟩ := a.approximate_laplacians_in_chart_smooth gs hv sub he
  exact ⟨⟨f, fun j => (hf j).of_le (by simp)⟩, h⟩

variable [Fintype κ]

/-- A single smooth test approximates the value and every prescribed
Laplacian uniformly. No uniform ellipticity constant is input. -/
theorem approximate_laplacians_smooth {v : M → ℝ} (hv : a.Twice v) {ε : ℝ} (he : 0 < ε) :
    ∃ f : M → ℝ, a.SmoothScalar f ∧ (∀ x, |f x - v x| ≤ ε) ∧
      ∀ j x, |(gs j).laplacian f x - (gs j).laplacian v x| ≤ ε := by
  let δ := ε / (Fintype.card κ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let V (i : κ) := a.cutoffs.w i * v
  have reg (i : κ) : a.Twice (V i) := fun j => (a.cutoffs_test i j).mul (hv j)
  have supp (i : κ) : tsupport (V i) ⊆ (a.e i).target :=
    tsupport_mul_subset_left.trans (a.cutoffs.support i)
  choose F smooth near using fun i => a.approximate_laplacians_in_chart_smooth gs (reg i) (supp i) hd
  have sum : ∑ i, V i = v := by
    funext x
    simp only [V, Finset.sum_apply, Pi.mul_apply, ← Finset.sum_mul, a.cutoffs.one, one_mul]
  have bound (p q : κ → ℝ) (h : ∀ i, |p i - q i| ≤ δ) :
      |∑ i, p i - ∑ i, q i| ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hF (i : κ) : a.Twice (F i) := fun j => (smooth i j).of_le (by simp)
  refine ⟨∑ i, F i, ?_, ?_, ?_⟩
  · intro j
    simpa only [Function.comp_def, Finset.sum_apply] using
      (ContDiffOn.sum (s := Finset.univ) (f := fun i => F i ∘ a.e j) fun i _ => smooth i j)
  · intro x
    rw [← sum, Finset.sum_apply, Finset.sum_apply]
    exact bound _ _ fun i => (near i x).1
  · intro j x
    rw [← sum, (gs j).laplacian_sum _ hF, (gs j).laplacian_sum _ reg]
    exact bound _ _ fun i => (near i x).2 j

/-- The C⁴ formulation used by the segment Poisson argument. -/
theorem approximate_laplacians {v : M → ℝ} (hv : a.Twice v) {ε : ℝ} (he : 0 < ε) :
    ∃ f : a.Test4, (∀ x, |f.val x - v x| ≤ ε) ∧
      ∀ j x, |(gs j).laplacian f.val x - (gs j).laplacian v x| ≤ ε := by
  obtain ⟨f,hf,h⟩ := a.approximate_laplacians_smooth gs hv he
  exact ⟨⟨f, fun j => (hf j).of_le (by simp)⟩, h⟩

end Kahler.ComplexCover
