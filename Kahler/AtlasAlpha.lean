module

public import Kahler.AlphaPropagation
public import Kahler.WeakCover
import Kahler.CoverShift
public import Kahler.DiscAlpha
import Kahler.ChartIntegralUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # From the disc estimate to the α-invariant of continuous weak PSH potentials

Approximate the local primitive to error 1/2 and shift down by the
background maximum plus 1/2. The total loss at the base point is at
most the background oscillation plus one. The chart
density bound is divided by the reference mass in the same Haar units.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [ConnectedSpace X] {a : ComplexCover ι κ X}

/-- The point supplying the local lower bound may vary with the
potential. A ball of radius r/2 about that point covers the entire
fixed neighborhood of radius r/4. -/
theorem DiscAlpha.invariant (d : DiscAlpha) (b : a.Potential)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) b.WeakPSH := by
  apply AlphaInvariant.of_local
  intro p
  let i := a.index p
  let z := a.point p
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((a.e i).open_source.mem_nhds (a.point_mem p))
  let r := R / 6
  have hr : 0 < r := by unfold r; positivity
  have fit : Metric.ball z (r/4) ⊆ closedBall z R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by unfold r; linarith))
  have op := (a.e i).isOpen_image_of_subset_source isOpen_ball (fit.trans sub)
  refine ⟨a.e i '' Metric.ball z (r/4),op,⟨z,mem_ball_self (by positivity),a.point_eq p⟩,?_⟩
  have compact := isCompact_closedBall z R
  have ne : (closedBall z R).Nonempty := ⟨z,mem_closedBall_self hR.le⟩
  have cont := (b.smooth i).continuousOn.mono sub
  obtain ⟨l,_,low⟩ := compact.exists_isMinOn ne cont
  obtain ⟨h,_,high⟩ := compact.exists_isMaxOn ne cont
  obtain ⟨q,hq,density⟩ := compact.exists_isMaxOn ne ((b.continuous_density i).mono sub)
  let L := b.v i l
  let H := b.v i h
  let D := b.density i q
  have hd : 0 < D := b.density_pos i q (sub hq)
  have factor := div_pos hd (b.referenceMass_pos ν)
  intro B
  have hB : 0 < max 1 (B + H - L + 1) := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε,C,he,hC,est⟩ := d.ball ν hr hB
  refine ⟨ε,D / b.referenceMass ν * C,he,mul_pos factor hC,?_⟩
  rintro φ weak cφ top ⟨_,⟨x,hx,rfl⟩,start⟩
  have dx : dist x z < r/4 := mem_ball.mp hx
  have outer : closedBall x (4*r) ⊆ closedBall z R :=
    closedBall_subset_closedBall' (by unfold r at dx ⊢; linarith only [dx,hR])
  have inner : closedBall x (r/2) ⊆ closedBall x (4*r) :=
    closedBall_subset_closedBall (by linarith only [hr])
  have cover : Metric.ball z (r/4) ⊆ closedBall x (r/2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by
      rw [dist_comm z x]; linarith only [dx]))
  obtain ⟨V,opV,inc,_,approx⟩ :=
    (weak i).smooth_approximation (a.e i).open_source compact sub
  obtain ⟨g,reg,psh,close⟩ := approx (1/2) (by norm_num)
  let w (y : ι → ℂ) := g y - (H + 1/2)
  have smooth : ContDiff ℝ 2 w := (reg.of_le (by simp)).sub contDiff_const
  have cmp (y) (hy : y ∈ closedBall z R) : w y ≤ φ (a.e i y) := by
    have err := (abs_le.mp (close y (inc hy))).2
    change g y - (b.v i y + φ (a.e i y)) ≤ _ at err
    have upper : b.v i y ≤ H := high hy
    dsimp only [w]
    linarith only [err,upper]
  have center : -max 1 (B + H - L + 1) ≤ w x := by
    apply (neg_le_neg (le_max_right _ _)).trans
    have floor : L ≤ b.v i x := low (fit hx)
    have err := (abs_le.mp (close x (inc (fit hx)))).1
    change _ ≤ g x - (b.v i x + φ (a.e i x)) at err
    dsimp only [w]
    linarith only [start,floor,err]
  have bound := est x w (fun _ _ => smooth.contDiffAt) (fun y hy => by
    unfold w
    rw [ComplexHessian.gram_complexify_sub_const]
    exact (continuousPSHOn_iff_gram opV (reg.of_le (by simp)).contDiffOn).mp psh
      y (inc (outer hy))) (fun y hy => (cmp y (outer hy)).trans (top _)) center
  have src := (inner.trans outer).trans sub
  have hk := isCompact_closedBall x (r/2)
  have cg : Continuous (fun y => Real.exp (-ε * φ y)) := (continuous_const.mul cφ).rexp
  refine (b.probability_integral_le_chart ν hk src hd.le
    (fun y hy => density (outer (inner hy))) op.measurableSet
    (image_mono cover) cg (fun _ => (Real.exp_pos _).le)).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ bound) factor.le
  refine setIntegral_mono_on
    ((cg.comp_continuousOn ((a.e i).continuousOn.mono src)).integrableOn_compact hk)
    ((continuousOn_const.mul smooth.continuous.continuousOn).rexp.integrableOn_compact hk)
    hk.measurableSet (fun y hy => Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonpos_left (cmp y (outer (inner hy))) (neg_nonpos.mpr he.le)

end Kahler
