module

public import Kahler.ChartIntegralLimit
public import Kahler.AtlasMetricBounds
public import Kahler.GradientActionChart
public import Kahler.GradientDbar
import Kahler.HolomorphicL2
import Kahler.MetricGradientRegular
import Mathlib.Tactic.NormNum

/-! # Recovering the Dirichlet seminorm from local gradient limits

The limit gradient is raised using the limit metric. For the energy of
a difference, both differentials must first be raised using the same
moving metric. Joint continuity on the charts justifies this change.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set Filter MatrixCalculus ComplexCoordinates ComplexHessian
open scoped Topology Matrix.Norms.Operator Matrix ComplexOrder

theorem continuousAt_metricGradient {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : T} {B : T → E →L[ℝ] E →L[ℝ] ℝ} {L : T → E →L[ℝ] ℝ}
    (pos : ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v)
    (hb : ContinuousAt B x) (hd : ContinuousAt L x) :
    ContinuousAt (fun y => metricGradient (B y) (L y)) x := by
  have inv := (metricFlip_invertible pos.self_of_nhds).contDiffAt_map_inverse (n := 1)
  have flip : ContinuousAt (fun y => (B y).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.continuousAt.comp hb
  have di := inv.continuousAt.comp (f := fun y => (B y).flip) flip
  exact (di.clm_apply hd).congr (pos.mono fun y hy => (metricGradient_eq_inverse hy (L y)).symm)

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

namespace Potential
variable (k : a.Potential) {f g : M → ℝ} {i : κ} {z : ι → ℂ}

theorem chartMetricGradient_sub (hf : a.Twice f) (hg : a.Twice g) (hz : z ∈ (a.e i).source) :
    k.chartMetricGradient (f - g) i z =
      k.chartMetricGradient f i z - k.chartMetricGradient g i z := by
  have pos := realMetricForm_pos (show (k.metric i z).PosDef from k.positive _ _ hz)
  have reg {v : M → ℝ} (hv : a.Twice v) :=
    ((hv i).contDiffAt ((a.e i).open_source.mem_nhds hz)).differentiableAt (by norm_num)
  unfold chartMetricGradient
  rw [show (f - g) ∘ a.e i = f ∘ a.e i - g ∘ a.e i from rfl, fderiv_sub (reg hf) (reg hg)]
  simp only [metricGradient_eq_inverse pos, map_sub]

theorem gradEnergy_le_chart (hf : a.Twice f) (hz : z ∈ (a.e i).source) :
    k.gradEnergy f (a.e i z) ≤ ‖realMetricForm (k.metric i z)‖ *
      ‖k.chartMetricGradient f i z‖ ^ 2 := by
  let u := k.chartMetricGradient f i z
  let B := realMetricForm (k.metric i z)
  have pos := realMetricForm_pos (show (k.metric i z).PosDef from k.positive _ _ hz)
  have eq : B u u = 2 * k.gradEnergy f (a.e i z) := by
    exact (metricGradient_apply pos (fderiv ℝ (f ∘ a.e i) z) u).trans
      ((k.gradientAction_chart hf hf hz).trans (congrArg (2 * ·) (k.gradientAction_self hf _)))
  have le := B.le_opNorm₂ u u
  rw [eq, Real.norm_of_nonneg (mul_nonneg zero_le_two (k.gradEnergy_nonneg f _)), mul_assoc,
    ← sq] at le
  exact (le_mul_of_one_le_left (k.gradEnergy_nonneg f _) one_le_two).trans le

end Potential

namespace UnitAtlas
variable {A : Type*} [TopologicalSpace A] {D : Set A} {b : A → a.Potential}
  (w : a.UnitAtlas) (fam : ∀ i, BallFamily D (fun p => (b p).v i))
  {p : ℕ → A} {l : A}
include w fam

theorem continuousAt_family_chartMetricGradient {f : M → ℝ} (hf : a.Twice f)
    (i : κ) (q : A) {z : W} (hz : z ∈ (a.e i).source) :
    ContinuousAt (fun t : A × W => (b t.1).chartMetricGradient f i t.2) (q,z) := by
  let G (t : A × W) := (b t.1).metric i t.2
  have cg : ContinuousAt G (q,z) := w.continuousAt_family_metric fam i q hz
  have cB : ContinuousAt (fun t => realMetricForm (G t)) (q,z) :=
    realMetricFormCLM.continuous.continuousAt.comp cg
  have df := (hf i).contDiffAt ((a.e i).open_source.mem_nhds hz)
  have cL : ContinuousAt (fun t : A × W => fderiv ℝ (f ∘ a.e i) t.2) (q,z) :=
    (df.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := Prod.snd) continuousAt_snd
  refine continuousAt_metricGradient ?_ cB cL
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.eventually_mem hz)] with t ht
  exact realMetricForm_pos (show (G t).PosDef from (b t.1).positive _ _ ht)

theorem tendsto_chartMetricGradient {f : M → ℝ} (hf : a.Twice f)
    (hp : Tendsto p atTop (𝓝 l)) (i : κ) :
    TendstoLocallyUniformlyOn (fun n => (b (p n)).chartMetricGradient f i)
      ((b l).chartMetricGradient f i) atTop (a.e i).source := by
  exact locally_uniform_of_joint (a.e i).open_source
    (f := fun q => (b q).chartMetricGradient f i) hp
    (fun _ hz => w.continuousAt_family_chartMetricGradient fam hf i l hz)

variable [CompactSpace A]

theorem metric_density_upper (i : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ∀ z ∈ ball (0 : W) 1,
      (b q).density i z ≤ C ∧ ‖realMetricForm ((b q).metric i z)‖ ≤ C := by
  let S := (univ : Set A) ×ˢ closedBall (0 : W) 1
  let G (t : A × W) := (b t.1).metric i t.2
  have compact : IsCompact S := isCompact_univ.prod (isCompact_closedBall _ _)
  have cg : ContinuousOn G S := fun t ht =>
    (w.continuousAt_family_metric fam i t.1 (w.inside i ht.2)).continuousWithinAt
  have det := (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn cg
  have form : ContinuousOn (fun t => ‖realMetricForm (G t)‖) S :=
    ((continuous_norm (E := W →L[ℝ] W →L[ℝ] ℝ)).comp
      (realMetricFormCLM (ι := ι)).continuous).comp_continuousOn cg
  obtain ⟨C,hC⟩ := compact.bddAbove_image (det.sup form)
  refine ⟨max 0 C,le_max_left _ _,fun q z hz => ?_⟩
  exact max_le_iff.mp ((hC (mem_image_of_mem _ (show (q,z) ∈ S from
    ⟨mem_univ _,ball_subset_closedBall hz⟩))).trans (le_max_right 0 C))

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {V : ℝ}

theorem tendsto_dirichlet_of_chart
    (vol : ∀ q, ((b q).volume ν).real univ = V) {v : ℕ → M → ℝ}
    (hv : ∀ n, a.Twice (v n))
    (conv : ∀ i, ∀ K ⊆ ball (0 : W) 1, IsCompact K →
      Tendsto (fun n => ∫ z in K, ‖(b (p n)).chartMetricGradient (v n) i z‖^2 ∂ν)
        atTop (𝓝 0)) :
    Tendsto (fun n => (b (p n)).dirichlet ν (v n)) atTop (𝓝 0) := by
  choose C hC bound using w.metric_density_upper fam
  have lim := w.tendsto_volume_integral_zero ν
    (b := fun n => b (p n)) (g := fun n => (b (p n)).gradEnergy (v n))
    (fun n => (b (p n)).continuous_gradEnergy (hv n))
    (fun n => (b (p n)).gradEnergy_nonneg (v n))
    (fun i => ⟨C i,hC i,fun n z hz => (bound i (p n) z hz).1⟩)
  have small (i) (K : Set W) (sub : K ⊆ ball 0 1) (hk : IsCompact K) :
      Tendsto (fun n => ∫ z in K, (b (p n)).gradEnergy (v n) (a.e i z) ∂ν)
        atTop (𝓝 0) := by
    have src := sub.trans (ball_subset_closedBall.trans (w.inside i))
    have h := (conv i K sub hk).const_mul (C i)
    rw [mul_zero] at h
    refine squeeze_zero (fun n => integral_nonneg (fun _ =>
      (b (p n)).gradEnergy_nonneg _ _)) (fun n => ?_) h
    have cg : ContinuousOn ((b (p n)).chartMetricGradient (v n) i) K :=
      fun _ hz => ((b (p n)).contDiffAt_chartMetricGradient (hv n)
        (src hz)).continuousAt.continuousWithinAt
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      (b (p n)).gradEnergy_nonneg _ _) (((cg.norm.pow 2).integrableOn_compact hk).const_mul _) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact ((b (p n)).gradEnergy_le_chart (hv n) (src hz)).trans
      (mul_le_mul_of_nonneg_right (bound i (p n) z (sub hz)).2 (sq_nonneg _))
  have final := (lim small).const_mul V⁻¹
  rw [mul_zero] at final
  refine final.congr fun n => ?_
  rw [Potential.dirichlet, Potential.probability, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← measureReal_def, vol]

/-- Recovery of a strong limit in the moving Dirichlet seminorm from
strong convergence of vector fields on compact subsets of the balls.
The volume hypothesis holds in a fixed class by `Represents.mass_real`. -/
theorem tendsto_dirichlet_sub_of_chart (hp : Tendsto p atTop (𝓝 l))
    (vol : ∀ q, ((b q).volume ν).real univ = V) (v : ℕ → a.Test4) (y : a.Test4)
    (conv : ∀ i, ∀ K ⊆ ball (0 : W) 1, IsCompact K →
      Tendsto (fun n => ∫ z in K, ‖(b (p n)).chartMetricGradient (v n).val i z -
        (b l).chartMetricGradient y.val i z‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => (b (p n)).dirichlet ν ((v n).val - y.val)) atTop (𝓝 0) := by
  refine w.tendsto_dirichlet_of_chart fam ν (p := p) vol
    (v := fun n => (v n).val - y.val) (fun n => Test4.twice (v n - y)) ?_
  intro i K sub hk
  let U (n) := (b (p n)).chartMetricGradient (v n).val i
  let Y (q) := (b q).chartMetricGradient y.val i
  have src := sub.trans (ball_subset_closedBall.trans (w.inside i))
  have cy (q) : ContinuousOn (Y q) (a.e i).source := fun _ hz =>
    ((b q).contDiffAt_chartMetricGradient (Test4.twice y) hz).continuousAt.continuousWithinAt
  have fixed := integral_sq_of_locally_uniform (μ := ν)
    (w.tendsto_chartMetricGradient fam (Test4.twice y) hp i)
    (fun n => cy (p n)) (cy l) hk src
  have lim := ((conv i K sub hk).add fixed).const_mul 2
  rw [add_zero, mul_zero] at lim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) lim
  have cu : ContinuousOn (U n) K := fun _ hz =>
    ((b (p n)).contDiffAt_chartMetricGradient (Test4.twice (v n)) (src hz)).continuousAt.continuousWithinAt
  have cmp := integral_sq_le_of_triangle (μ := ν.restrict K)
    (f := fun z => U n z - Y (p n) z)
    (g := fun z => U n z - Y l z) (h := fun z => Y (p n) z - Y l z)
    (((cu.sub ((cy (p n)).mono src)).norm.pow 2).aestronglyMeasurable hk.measurableSet)
    (((cu.sub ((cy l).mono src)).norm.pow 2).integrableOn_compact hk)
    ((((cy (p n)).sub (cy l)).norm.pow 2).mono src |>.integrableOn_compact hk)
    (Eventually.of_forall fun z => by
      simpa using norm_sub_le (U n z - Y l z) (Y (p n) z - Y l z))
  refine Eq.trans_le ?_ cmp.2
  exact setIntegral_congr_fun hk.measurableSet fun z hz => by
    rw [(b (p n)).chartMetricGradient_sub (Test4.twice (v n)) (Test4.twice y) (src hz)]

end UnitAtlas
end ComplexCover
end Kahler
