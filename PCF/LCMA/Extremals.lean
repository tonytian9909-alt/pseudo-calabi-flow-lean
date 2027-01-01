module

public import PCF.LCMA.Peak
public import PCF.LCMA.RicciGrowth
public import PCF.LCMA.Balls
public import Kahler.PeakIteration
public import Kahler.PeakPoincare
public import Kahler.ChartMean
public import Kahler.PointExtension
import Kahler.PeakCharts
import Kahler.ChartArea
import Kahler.ImplicitDensity
import Kahler.CoverAubinCocycleSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local extremal problem on the implicit metric

The coordinate measure is the pushforward of restricted Haar measure.
Volumes use the probability of the implicit metric itself. The
comparison constant for these two measures is fixed before choosing
a slice, implicit step, pole or chart. No time derivative enters.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory Metric Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {B C : ℝ}

/-- Intermediate conclusion of Tian–Zheng §§3.1–3.4. At a fixed metric one
needs the minimum, weighted Poincaré, and a local mean-value bound.
The exponent in the potential is 1/c₀ = 2D², as in (3.26). -/
def ExtremalTheory (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ConnectedSpace X → 0 < Fintype.card ι →
  ∀ B C m D : ℝ, 0 ≤ B → 0 < C → 0 < m → 1 ≤ D →
  ∃ M : ℝ, 1 ≤ M ∧ ∀ k : a.Potential, k.Smooth →
    (∃ ψ, b.Represents k ψ) → (∀ x, |b.ratio k x| ≤ B) →
    ∀ r, 0 < r → r ≤ 1 → k.RicciLower (C/r) →
    ∀ (i : κ) (z : ι → ℂ) (R : ℝ), 0 < R → R ≤ 1 →
      closedBall z R ⊆ (a.e i).source →
      (∀ y ∈ ball z R, 1 ≤ m * b.density i y ∧ b.density i y ≤ m) →
      ∀ (q : X) (S : Set X), q ∈ S → S ⊆ (a.e i) '' ball z R →
      (∀ y ∈ S, {x | k.chartDistance y x / Real.sqrt r < 2} ⊆ (a.e i) '' ball z R) →
      PeakTests ((ν.restrict (ball z R)).map (a.e i)) (k.probability ν)
        (fun x y => k.chartDistance x y / Real.sqrt r)
        (fun x => (2*D^2/r) * k.v i ((a.e i).symm x))
        q S (a.holomorphicClass i (ball z R)) D M

variable [Nonempty X]

/-- Two independent static problems feed the construction. The
intrinsic mean-value estimate is applied only after regularization.
The minimizing function may vanish on the integration ball. -/
theorem extremal_of_tests (w : a.Partition) (minima : a.MinimumPoincare ν)
    (mean : a.LocalLogMean ν) : ExtremalTheory b ν := by
  intro conn hn B C m D _ hc hm hd
  have dp := zero_lt_one.trans_le hd
  have pos : 0 < 2*D^2 := by positivity
  obtain ⟨M,mp,est⟩ := mean.in_chart (b := b) w conn hn B hm hc pos
  refine ⟨M,mp,?_⟩
  intro k smooth repr bound r hr _ ric i z R hR _ sub cap q S hq region inside
  have chart := ball_subset_closedBall.trans sub
  have localMean := est k smooth repr bound r hr ric i _ isOpen_ball chart
    measure_ball_lt_top.ne cap
  intro j β hb hi
  obtain ⟨h,min,pi⟩ := minima.dyadic hn smooth hR sub (region hq) pos hr j β hb hi
  refine ⟨h,min,pi,?_⟩
  intro y hy
  exact (localMean y (inside y hy) j).extremal chart measureReal_nonneg
    (zero_le_one.trans mp) hb hi min

omit [Fintype κ] [BorelSpace X] in
/-- A volume floor at each fixed time suffices. It controls only
the number of backward steps. -/
private theorem floor_at (cmp : DistanceComparison d B (rescaled p))
    (h : H) (hf : ∀ x, |d.F h x| ≤ B) (r : ℝ) (hr : 0 < r) (hi : r ≤ 1)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ v : ℝ, 0 < v ∧ ∀ q, v ≤ dyadicVolume μ (rescaled p h r) 0 q := by
  obtain ⟨L,k,hl,_,up⟩ := cmp.upper
  have pos : 0 < L / r^k := by positivity
  refine ⟨_,ballVolumeFloor_pos μ (inv_pos.mpr pos),fun q =>
    (ballVolumeFloor_le μ _ q).trans (measureReal_mono ?_)⟩
  intro x hx
  change dyadicDistance (rescaled p h r) 0 q x < 1
  rw [dyadicDistance_zero]
  refine (up h hf r hr hi q x).trans_lt ?_
  rw [dist_comm]
  exact (mul_lt_mul_of_pos_left (mem_ball.mp hx) pos).trans_eq (mul_inv_cancel₀ pos.ne')


theorem ExtremalTheory.peaks (theory : ExtremalTheory b ν) (point : PointL2 ν)
    (w : a.Partition) (conn : ConnectedSpace X) (hn : 0 < Fintype.card ι)
    (smooth : SmoothImplicit p) (hB : 0 ≤ B) (hc : 0 < C)
    (lower : ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ s, 0 < s → s ≤ 1 → ∀ k : a.Potential,
      k.Represents (p h).val (fun x => -s * b.ratio k x) → k.RicciLower (C/s))
    (ext : a.RicciBalls) (cmp : DistanceComparison d B (rescaled p))
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    LocalPeaks d p B (rescaled p) := by
  obtain ⟨A,V,ha,hv,growth⟩ := growth_of_ricci (ν := ν) conn hn smooth hc lower ext cmp
  let D := 2*A+2
  have hd : 1 ≤ D := by unfold D; linarith
  have dp := zero_lt_one.trans_le hd
  obtain ⟨U,m,hu,hm,charts⟩ := b.peak_charts
  obtain ⟨L,hl,area⟩ := b.area_le ν
  obtain ⟨M,hmv,fam⟩ := theory conn hn B C m D hB hc hm hd
  obtain ⟨H₀,_,pt⟩ := point.apply (a := a) hn
  obtain ⟨J,hj,peak⟩ := PeakFamily.uniform_decay (X := X) (zero_le_one.trans ha)
    hv (by unfold D; linarith : 2*A < D) (by unfold D; linarith) hmv
    (by positivity : 0 < L*m*Real.exp B)
  obtain ⟨T,ht,hi,inside⟩ := cmp.localize hu zero_lt_two
  refine ⟨2*D^2,J,U,T,by positivity,hj.le,hu,ht,?_⟩
  intro h hf r hr rt k step
  have ri := rt.trans hi
  have key := growth h hf r hr ri k step
  obtain ⟨v,vp,floor⟩ := floor_at cmp h hf r hr ri (k.probability ν)
  obtain ⟨β,hβ,half,decay⟩ := peak _ _ key H₀ v vp
  have eq := rescaled_eq (p := p) (h := h) hr step
  obtain ⟨_,hu'⟩ := (p h).property
  have repr := hu'.symm.diff step.symm
  have bound := step.implicit_density hr (show ∀ x, |b.ratio (p h).val x| ≤ B by
    rw [density]; exact hf)
  intro q
  obtain ⟨i,z,R,hR,small,sub,cap,large⟩ := charts q
  have src := ball_subset_closedBall.trans sub
  have incl := (closedBall_subset_closedBall (show U ≤ 2*U by linarith)).trans large
  have hq := mem_closedBall_self (x := q) hu.le
  have inner (y) (hy : y ∈ closedBall q U) :
      {x | k.chartDistance y x / Real.sqrt r < 2} ⊆ (a.e i) '' ball z R := by
    intro x hx
    have localize := inside h hf r hr rt y
    rw [eq] at localize
    have hxy := localize hx
    change dist y x < U at hxy
    apply large
    rw [mem_closedBall,dist_comm]
    linarith only [hxy,dist_triangle q y x,dist_comm y q,mem_closedBall.mp hy]
  have tests := fam k (smooth h r hr k step) ⟨_,repr⟩ bound r hr ri
    (lower h hf r hr ri k step) i z R hR small sub cap q _ hq incl inner
  rw [← eq] at tests
  have nn (y) : 0 ≤ rescaled p h r q y := by
    rw [eq]
    exact div_nonneg (Chain.distance_nonneg k.step q y) (Real.sqrt_nonneg _)
  have metric := cmp.metric h hf
  have lip (x y) : |rescaled p h r q y - rescaled p h r q x| ≤ rescaled p h r x y := by
    have rev := metric.triangle r hr ri q y x
    rw [metric.symm r hr ri y x] at rev
    apply abs_le.mpr
    constructor <;> linarith only [rev,metric.triangle r hr ri q x y]
  obtain ⟨u,data⟩ := tests.family dp (cmp.continuous h hf r hr ri q) nn lip

  have lo := area i _ isOpen_ball src m hm (fun y hy => (cap y hy).1)
  let μ := (ν.restrict (ball z R)).map (a.e i)
  have cm (s : Set X) (hs : MeasurableSet s) :
      μ.real s ≤ L*m*Real.exp B * (k.probability ν).real s := by
    have cmp' := measureReal_exp_density_le (b.continuous_ratio k).neg
      (exp_density_inv (b.continuous_ratio k) (repr.probability_ratio w ν))
      (fun x => (neg_le_abs _).trans (bound x)) hs
    rw [mul_assoc (L*m),mul_comm (Real.exp B)]
    exact (lo s hs).trans (mul_le_mul_of_nonneg_left cmp' (mul_pos hl hm).le)
  let _ : IsFiniteMeasure (ν.restrict (ball z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ex := pt k i z R hR small sub q (incl hq) (2*D^2/r) (by positivity)
  have dec := decay q (floor q) (cmp.continuous h hf r hr ri q).measurable μ cm
    _ _ _ _ hq (a.holomorphicClass_fourth i _) ex data
  have min := data.minimum 0 β hβ half
  obtain ⟨g,hg,geq⟩ := min.mem
  have pe := min.value
  rw [geq] at dec pe
  have tgt : closedBall q U ⊆ (a.e i).target := incl.trans
    (image_subset_iff.mpr fun _ hx => (a.e i).map_source (src hx))
  refine ⟨i,g,β/2,half_pos hβ,by linarith,tgt,pe,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,ey⟩ := incl hx
    rw [← ey,(a.e i).left_inv (src hy)]
    exact hg y hy
  intro y hy
  apply dec y hy (nn y)
  intro x
  rw [(cmp.metric h hf).symm r hr ri y x]
  exact (cmp.metric h hf).triangle r hr ri q x y

end PCF.LCMA
