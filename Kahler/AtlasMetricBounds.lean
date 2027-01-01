module

public import Kahler.BallHessianSize
import Mathlib.Tactic.NormNum

/-! # Metric bounds on the closed unit balls for a compact family

Spatial derivatives are initially jointly continuous only on the open
balls. Use another chart at every boundary point before taking extrema.
The constants need no continuous choice of frames or eigenvectors.
-/
@[expose] public section
namespace Kahler.ComplexCover.UnitAtlas
open Set Metric Filter MatrixCalculus ComplexHessian ComplexCoordinates
open scoped Matrix.Norms.Operator Topology ComplexOrder Matrix

variable {A ι κ M : Type*} [TopologicalSpace A] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] {a : ComplexCover ι κ M} {D : Set A} {b : A → a.Potential}
  (atlas : a.UnitAtlas) (fam : ∀ i, BallFamily D (fun p => (b p).v i))
local notation "W" => (ι → ℂ)
include atlas fam

theorem continuousAt_family_metric (i : κ) (p : A) {z : W} (hz : z ∈ (a.e i).source) :
    ContinuousAt (fun q : A × W => (b q.1).metric i q.2) (p,z) := by
  obtain ⟨j,y,hy,eq⟩ := atlas.cover (a.e i z)
  have src := atlas.inside j (ball_subset_closedBall hy)
  have tgt : a.e i z ∈ (a.e j).target := eq ▸ (a.e j).map_source src
  have mem : a.tr i j z ∈ ball 0 1 := by
    rwa [show a.tr i j z = y from (congrArg (a.e j).symm eq.symm).trans ((a.e j).left_inv src)]
  have tr : ContDiffAt ℂ 2 (a.tr i j) z := (a.transition i j _ hz tgt).of_le (by norm_num)
  have cr : ContinuousAt (a.tr i j) z := tr.continuousAt
  have changeChart : ContinuousAt (fun q : A × W => (q.1,a.tr i j q.2)) (p,z) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := a.tr i j) (f := Prod.snd) cr (continuousAt_snd (p := (p,z))))
  have c : ContinuousAt (fun q : A × W => (b q.1).metric j q.2) (p,a.tr i j z) :=
    (fam j).continuousAt_gram p mem
  have cm := c.comp (f := fun q : A × W => (q.1,a.tr i j q.2)) changeChart
  have J := jac_smooth tr
  refine (((J.continuousAt.comp (continuousAt_snd (p := (p,z)))).mul cm).mul
    ((contDiffAt_adjoint J).continuousAt.comp continuousAt_snd)).congr ?_
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.eventually_mem hz),
    continuousAt_snd.eventually (((a.e i).continuousAt hz).eventually
      ((a.e j).open_target.eventually_mem tgt))] with q hi hj
  exact ((b q.1).congruence hi hj).symm

omit atlas fam in
/-- Joint continuity at one parameter along an open set suffices for
local uniform convergence there. -/
theorem _root_.Kahler.locally_uniform_of_joint {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {s : Set X} (hs : IsOpen s) {f : A → X → Y} {p : ℕ → A} {l : A}
    (hp : Tendsto p atTop (𝓝 l))
    (h : ∀ x ∈ s, ContinuousAt (fun q : A × X => f q.1 q.2) (l,x)) :
    TendstoLocallyUniformlyOn (fun n => f (p n)) (f l) atTop s := by
  refine hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx => ?_
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hy : Tendsto (fun q : ℕ × X => q.2) L (𝓝 x) := tendsto_snd
  have hq : Tendsto (fun q : ℕ × X => p q.1) L (𝓝 l) := hp.comp tendsto_fst
  have ct := (h x hx).tendsto
  have first : Tendsto (fun q : ℕ × X => f l q.2) L (𝓝 (f l x)) :=
    ct.comp ((tendsto_const_nhds (x := l)).prodMk_nhds hy)
  have second : Tendsto (fun q : ℕ × X => f (p q.1) q.2) L (𝓝 (f l x)) :=
    ct.comp (hq.prodMk_nhds hy)
  exact (Uniform.tendsto_nhds_left.mp first).uniformity_trans (Uniform.tendsto_nhds_right.mp second)

/-- Convergence in the parameter gives locally uniform convergence of
the metrics, also on charts that meet the boundary of a unit ball. -/
theorem metric_limit {p : ℕ → A} {l : A} (hp : Tendsto p atTop (𝓝 l)) (i : κ) :
    TendstoLocallyUniformlyOn (fun n => (b (p n)).metric i) ((b l).metric i)
      atTop (a.e i).source :=
  locally_uniform_of_joint (a.e i).open_source (f := fun t => (b t).metric i) hp
    (fun _ hx => atlas.continuousAt_family_metric fam i l hx)

omit atlas fam in
private theorem matrix_bounds {P : Type*} [TopologicalSpace P] {S : Set P}
    (compact : IsCompact S) (G : P → Matrix ι ι ℂ) (j : ι)
    (cont : ∀ q ∈ S, ContinuousAt G q) (pos : ∀ q ∈ S, 0 < (G q).det.re) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ q ∈ S,
      (G q).trace.re ≤ C ∧ ((G q)⁻¹ j j).re ≤ C ∧ D ≤ (G q).det.re := by
  have det : ContinuousOn (fun q => (G q).det.re) S :=
    (Complex.continuous_re.comp (continuous_id.matrix_det)).comp_continuousOn
      (fun q hq => (cont q hq).continuousWithinAt)
  obtain ⟨D,hD,low⟩ := compact.exists_forall_le' det pos
  have tr : ContinuousOn (fun q => (G q).trace.re) S :=
    fun q hq => (continuousAt_trace_re (cont q hq)).continuousWithinAt
  have inv : ContinuousOn (fun q => ((G q)⁻¹ j j).re) S := by
    intro q hq
    have unit : IsUnit (G q).det :=
      isUnit_iff_ne_zero.mpr (fun h => by simpa [h] using pos q hq)
    have d := contDiff_inv (g := id) (n := 1) contDiffAt_id unit
    exact ((contDiffAt_entries.mp d j j).continuousAt.re.comp (f := G) (cont q hq)).continuousWithinAt
  obtain ⟨B,hB⟩ := compact.bddAbove_image (tr.sup inv)
  refine ⟨max 1 B,D,zero_lt_one.trans_le (le_max_left _ _),hD,fun q h => ?_⟩
  have high := (hB (mem_image_of_mem _ h)).trans (le_max_right 1 B)
  exact ⟨(max_le_iff.mp high).1,(max_le_iff.mp high).2,low _ h⟩

theorem metric_bounds [CompactSpace A] (i : κ) (j : ι) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ p, ∀ z ∈ ball (0 : W) 1,
      ((b p).metric i z).trace.re ≤ C ∧ (((b p).metric i z)⁻¹ j j).re ≤ C ∧
        D ≤ ((b p).metric i z).det.re := by
  let S := (univ : Set A) ×ˢ closedBall (0 : W) 1
  let G (q : A × W) := (b q.1).metric i q.2
  have compact : IsCompact S := isCompact_univ.prod (isCompact_closedBall _ _)
  have cont (q) (hq : q ∈ S) : ContinuousAt G q :=
    atlas.continuousAt_family_metric fam i q.1 (atlas.inside i hq.2)
  have pos (q) (hq : q ∈ S) : 0 < (G q).det.re :=
    (b q.1).density_pos i _ (atlas.inside i hq.2)
  obtain ⟨C,m,hC,hm,h⟩ := matrix_bounds compact G j cont pos
  exact ⟨C,m,hC,hm,fun p z hz => h (p,z) ⟨mem_univ _,ball_subset_closedBall hz⟩⟩

end Kahler.ComplexCover.UnitAtlas
