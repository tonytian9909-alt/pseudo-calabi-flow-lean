module

public import Kahler.GradientResidual
import Kahler.GradientDbar
import Mathlib.Tactic.NormNum

/-! # Compactness of potentials with strongly convergent moving gradients

The metric converges locally uniformly to a fixed smooth metric.
Estimate the error in the dual equation on each inner closed ball,
then apply scalar holomorphic compactness on its interior.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Metric Set MeasureTheory Filter
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {i : κ} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {Z : a.HolomorphicField} {k : a.Potential} {b : ℕ → a.Potential} {v : ℕ → a.Test4}
local notation "W" => (ι → ℂ)

namespace UnitAtlas
variable (w : a.UnitAtlas)
include w

theorem residual_small (hk : k.Smooth)
    (metric : TendstoLocallyUniformlyOn (fun n => (b n).metric i) (k.metric i) atTop (ball 0 1))
    {S K : Set W} (meas : MeasurableSet S) (inner : S ⊆ K) (sub : K ⊆ ball 0 1) (hc : IsCompact K)
    (lim : Tendsto (fun n => ∫ z in K,
      ‖(b n).chartMetricGradient (v n).val i z - Z.field i z‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in S, dbarMass (Z.residual k (v n).val i) z ∂ν) atTop (𝓝 0) := by
  have source := ball_subset_closedBall.trans (w.inside i)
  have cm (p : a.Potential) : ContinuousOn (p.metric i) (ball 0 1) :=
    ((Form.metric p).cont i).mono source
  have cz : ContinuousOn (Z.field i) K :=
    fun z hz => (Z.smooth i z (source (sub hz))).continuousAt.continuousWithinAt
  have grad (n) : ContinuousOn ((b n).chartMetricGradient (v n).val i) K :=
    fun _ hz => ((b n).contDiffAt_chartMetricGradient (Test4.twice (v n))
      (source (sub hz))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.bddAbove_image (((cm k).mono sub).norm.sup cz.norm)
  let C : ℝ := max B (B + 1)
  let D : ℝ := Fintype.card ι * (2 * (Fintype.card ι * C)^2)
  have met := integral_sq_of_locally_uniform (μ := ν) metric (fun n => cm (b n)) (cm k) hc sub
  have g := (lim.add met).const_mul D
  rw [add_zero, mul_zero] at g
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (dbarMass_nonneg _)) ?_ g
  have unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
    (metric.mono sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 one_pos] with n hn
  have ig : IntegrableOn (fun z => ‖(b n).chartMetricGradient (v n).val i z -
      Z.field i z‖^2) K ν := (((grad n).sub cz).norm.pow 2).integrableOn_compact (μ := ν) hc
  have im : IntegrableOn (fun z => ‖(b n).metric i z - k.metric i z‖^2) K ν :=
    ((((cm (b n)).sub (cm k)).norm.pow 2).mono sub).integrableOn_compact (μ := ν) hc
  rw [← integral_add ig im, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set ((ig.add im).const_mul D) (ae_of_all _ fun _ =>
    mul_nonneg (show 0 ≤ D by unfold D; positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Eventually.of_forall inner))
  refine integral_mono_of_nonneg (ae_of_all _ (dbarMass_nonneg _))
    ((ig.mono_set inner).add (im.mono_set inner) |>.const_mul D) ?_
  filter_upwards [ae_restrict_mem meas] with z hz
  have cap := max_le_iff.mp (hB (mem_image_of_mem _ (inner hz)))
  have bound : ‖(b n).metric i z‖ ≤ C := by
    refine (norm_le_norm_add_norm_sub' _ (k.metric i z)).trans ?_
    have e := hn z (inner hz)
    rw [dist_comm, dist_eq_norm] at e
    exact (add_le_add cap.1 e.le).trans (le_max_right _ _)
  exact Z.dbarMass_residual k hk (b n) (Test4.twice (v n)) (source (sub (inner hz))) bound
    (cap.2.trans (le_max_left _ _))

theorem residual_bounded (Z : a.HolomorphicField) (hk : k.Smooth)
    (mass : ∃ C : ℝ, ∀ n, (∫ z in ball (0 : W) 1, ‖(v n).val (a.e i z)‖^2 ∂ν) ≤ C)
    {S : Set W} (meas : MeasurableSet S) (s : S ⊆ ball 0 1) :
    ∃ C : ℝ, ∀ n, (∫ z in S, ‖Z.residual k (v n).val i z‖^2 ∂ν) ≤ C := by
  obtain ⟨B,hB⟩ := mass
  have cz : ContinuousOn (Z.contraction k i) (closedBall 0 1) :=
    fun _ hx => (Z.contraction_smooth k hk (w.inside i hx)).continuousAt.continuousWithinAt
  have t := s.trans ball_subset_closedBall
  let G := Z.contraction k i
  refine ⟨2 * (B + ∫ z in S, ‖G z‖^2 ∂ν), fun n => ?_⟩
  let F := complexify ((v n).val ∘ a.e i)
  have cf : ContinuousOn F (closedBall 0 1) :=
    (smooth_complexify ((v n).property i)).continuousOn.mono (w.inside i)
  have ig := (cz.norm.pow 2).integrableOn_compact (μ := ν) (isCompact_closedBall _ _)
  have hi := (cf.norm.pow 2).integrableOn_compact (μ := ν) (isCompact_closedBall _ _)
  have tri := integral_sq_le_of_triangle (f := F - G) (g := F) (h := G)
    ((((cf.sub cz).norm.pow 2).mono t).aestronglyMeasurable meas)
    (hi.mono_set t) (ig.mono_set t) (ae_of_all _ fun _ => norm_sub_le _ _)
  refine tri.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num))
  refine (setIntegral_mono_set (hi.mono_set ball_subset_closedBall)
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall s)).trans ?_
  simpa only [F, complexify, Function.comp_apply, Complex.norm_real, Pi.pow_apply] using hB n


/-- Simultaneous extraction on a finite atlas. The limit has the
prescribed antiholomorphic derivative on each smaller ball. -/
theorem local_potential_subseq [Finite κ] (solve : BallDbar ν) (hn : 0 < Fintype.card ι)
    (k : a.Potential) (hk : k.Smooth) (Z : a.HolomorphicField)
    (mass : ∀ i, ∃ C : ℝ, ∀ n, (∫ z in ball (0 : W) 1, ‖(v n).val (a.e i z)‖^2 ∂ν) ≤ C)
    (metric : ∀ i, TendstoLocallyUniformlyOn (fun n => (b n).metric i) (k.metric i)
      atTop (ball 0 1))
    (lim : ∀ i, ∀ K ⊆ ball 0 1, IsCompact K → Tendsto (fun n => ∫ z in K,
      ‖(b n).chartMetricGradient (v n).val i z - Z.field i z‖^2 ∂ν) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ F : κ → W → ℂ,
      (∀ i z, z ∈ ball 0 r → ContDiffAt ℝ ∞ (F i) z) ∧
      (∀ i z, z ∈ ball 0 r → DifferentiableAt ℂ (F i - Z.contraction k i) z) ∧
      ∀ i, ∀ K ⊆ ball 0 r, IsCompact K → Tendsto (fun n => ∫ z in K,
        ‖complexify ((v (φ n)).val ∘ a.e i) z - F i z‖^2 ∂ν) atTop (𝓝 0) := by
  have sub := closedBall_subset_ball (x := (0 : W)) hr'
  have src (i : κ) := (closedBall_subset_closedBall hr'.le).trans (w.inside i)
  choose C bd using fun i => w.residual_bounded Z hk (mass i) measurableSet_ball
    (ball_subset_ball hr'.le)
  obtain ⟨φ,mono,g,dg,conv⟩ := solve.holomorphic_subseq_family hn (F := fun i n =>
    Z.residual k (v n).val i) (B := C) (z := fun _ => 0) (R := fun _ => r)
    (fun _ => hr) (fun i n _ hz =>
      (Z.residual_smooth k hk (Test4.twice (v n)) (src i hz)).of_le (by norm_num)) bd
    (fun i => w.residual_small hk (metric i) measurableSet_ball ball_subset_closedBall sub
      (isCompact_closedBall _ _) (lim i _ sub (isCompact_closedBall _ _)))
  have reg (i) : ContDiffOn ℂ ∞ (g i) (ball 0 r) :=
    holomorphic_smooth isOpen_ball (fun z hz =>
      ((dg i z hz).of_le (by norm_num)).contDiffWithinAt)
  refine ⟨φ,mono,fun i => g i + Z.contraction k i,?_,?_,?_⟩
  · intro i z hz
    exact (((reg i).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ).add
      (Z.contraction_smooth k hk (src i (ball_subset_closedBall hz)))
  · intro i z hz
    rw [add_sub_cancel_right]
    exact (dg i z hz).differentiableAt (by norm_num)
  · intro i K inK hc
    refine (conv i K inK hc).congr fun n => ?_
    refine setIntegral_congr_fun hc.measurableSet fun z _ => ?_
    simp only [HolomorphicField.residual, Pi.sub_apply, Pi.add_apply, sub_sub, add_comm]

end UnitAtlas
end Kahler.ComplexCover
