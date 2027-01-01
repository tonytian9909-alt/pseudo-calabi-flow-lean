module

public import LCMA.ProjectedCapacity
public import LCMA.ScaledBallVolume
public import Kahler.ProjectedLevel
import Kahler.PeakCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform projected sets for the auxiliary balls

Tian–Zheng, (5.25)–(5.30), with both estimates in (5.28).
The coordinate chart at a center is fixed for all the scales, as needed
when forming the nested sequence of projected domains.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover Set MeasureTheory Metric
open scoped ContDiff

variable {m : ℕ} {κ X H : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] {a : ComplexCover (Fin (m+1)) κ X}
local notation "W" => (Fin (m+1) → ℂ)
variable (b : a.Potential)
local notation "μ₀" => b.probability MeasureTheory.volume

/-- The quantities on one scale used for both the capacity estimate
and the comparison with the relative extremal function. -/
structure ProjectionStep (g : a.Potential) (i : κ) (d : X → ℝ)
    (r I M A R L C τ c : ℝ) (χ : X → ℝ) : Prop where
  cutoff : ProjectionCutoff g μ₀ d r M A L χ
  volume : (g.probability MeasureTheory.volume).real {y | d y < R} / r^(m+1) ≤
    C * (μ₀).real {y | d y < 1} / r^(m+1)
  gain : g.DensityToPoint μ₀ (fun y => Real.exp (b.ratio g y))
    {y | d y < 8*M} {y | d y < M} {y | d y < I} r c
  capacity : ProjectionCapacity b i d r R L C τ χ
  mass : 3/4 * (μ₀).real {y | d y < M} ≤ (μ₀).real
    ({y | d y < M} ∩ {y | τ < projectedEnergy a i χ (a.planeProjection i y)})

/-- The chart and its radius are chosen before the slice and the
scale. In particular the coordinate projection is not reselected at
each index of the capacity chain. -/
def ProjectionSteps (d : Family H X) (p : H → b.SameClass) (B : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ U L : ℝ, 0 < U ∧ 0 < L ∧ ∀ I : ℝ, 1 ≤ I → ∃ M A c : ℝ, I < M ∧ 0 < A ∧ 0 < c ∧
    ∀ R : ℝ, 8*M < R → A < R → ∃ C T τ : ℝ, 0 < C ∧ 0 < T ∧ T ≤ 1 ∧ 0 < τ ∧
      ∀ x : X, ∃ (i : κ) (z : W) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ closedBall z s ⊆ (a.e i).source ∧
        ball x U ⊆ (a.e i).target ∧ ∀ h, (∀ y, |d.F h y| ≤ B) → ∀ r, 0 < r → r ≤ T →
          {y | δ h r x y < R} ⊆ a.e i '' ball z s ∧
          ∃ χ, ProjectionStep b (p h).val i (δ h r x) r I M A R L C τ c χ

variable {b} {p : H → b.SameClass} {d : Family H X} {B : ℝ} {δ : H → ℝ → X → X → ℝ}

theorem projection_steps (hn : 2 ≤ m+1) (fixed : FixedBarriers d p B δ)
    (cmp : DistanceComparison d B δ) (localEst : InteriorEstimates d p μ₀ B δ)
    (grow : BallGrowth d μ₀ B δ) (density : ∀ h, b.ratio (p h).val = d.F h)
    (smooth : ∀ h, (p h).val.Smooth) : ProjectionSteps b d p B δ := by
  obtain ⟨U,k,hu,hk,charts⟩ := b.peak_charts
  obtain ⟨L,hl,start⟩ := fixed.cutoffs cmp localEst density
  refine ⟨U,L,hu,hl,?_⟩
  intro I hi
  obtain ⟨M,A,c,hm,ha,hc,cut⟩ := start I hi
  refine ⟨M,A,c,hm,ha,hc,?_⟩
  intro R hR gap
  have mid : 1 ≤ M := hi.trans hm.le
  have big : M < R := by linarith only [mid,hR]
  obtain ⟨Q,hq,scale⟩ := grow.scaled_volume density (mid.trans big.le)
  obtain ⟨S,hs,si,make⟩ := cut R hR gap
  obtain ⟨T,ht,_,loc⟩ := cmp.localize (show 0 < 2*U by positivity) (ha.trans gap)
  obtain ⟨τ,hτ,high⟩ := b.projected_high (m+1) hn hk (half_pos ha) hq
  refine ⟨Real.exp B * Q,min S T,τ,by positivity,lt_min hs ht,(min_le_left _ _).trans si,hτ,?_⟩
  intro x
  obtain ⟨i,z,s,sp,s1,src,bd,sub⟩ := charts x
  have inner : ball x U ⊆ (a.e i).target := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := sub (mem_closedBall.mpr
      ((mem_ball.mp hy).le.trans (by linarith only [hu] : U ≤ 2*U)))
    exact (a.e i).map_source (src (ball_subset_closedBall hv))
  refine ⟨i,z,s,sp,s1,src,inner,?_⟩
  intro h hf r hr rt
  have rs := rt.trans (min_le_left _ _)
  have ri := rs.trans si
  have inc : {y | δ h r x y < R} ⊆ a.e i '' ball z s := by
    intro y hy
    have near : dist x y < 2*U := loc h hf r hr (rt.trans (min_le_right _ _)) x hy
    exact sub (mem_closedBall.mpr ((dist_comm y x).trans_le near.le))
  obtain ⟨gain,χ,cutoff⟩ := make h hf (smooth h) r hr rs x
  obtain ⟨v,w⟩ := scale h hf r hr ri x
  rw [Fintype.card_fin] at w
  rw [← density] at gain
  have hd := cmp.continuous h hf r hr ri x
  have chart : {y | δ h r x y < R} ⊆ (a.e i).target := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := inc hy
    exact (a.e i).map_source (src (ball_subset_closedBall hv))
  have cap := cutoff.capacity (by omega) hr hl hτ hd gap chart (p h).property w
  refine ⟨inc,χ,cutoff,w,gain,cap,?_⟩
  have ratio := v.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ₀) (show {y | δ h r x y < 1} ⊆ {y | δ h r x y < M} from
      fun _ hy => lt_of_lt_of_le hy mid)) hq.le)
  exact high (ball_subset_closedBall.trans src) bd
    (isOpen_lt hd continuous_const) inc
    cutoff.smooth (fun y => (cutoff.range y).1)
    (cutoff.support.trans (fun _ hy => lt_trans hy gap))
    (fun _ hy => lt_trans hy big) ratio cutoff.high

end LCMA
