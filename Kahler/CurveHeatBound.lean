module

public import Kahler.RealHarnack
public import Kahler.CoverResolvent
public import Kahler.SmoothMetric
import Kahler.BackgroundConnected
import Kahler.ChartMass
import Kahler.RechartDistance
import Kahler.RechartVolume
import Kahler.SlopeDifferential
import Kahler.CoverRicciShiftBounds
import Kahler.CompactIntegral
import Kahler.Heat.HeatOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A fixed-background heat estimate, including the curve in Tian–Zheng (5.44)

Apply the closed-manifold Li–Yau estimate to the positive-time
solution itself. Integration at twice the observation time gives
the L¹ to L∞ bound without assuming a pointwise heat kernel.
All times below use the Riemannian generator.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Metric MeasureTheory
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {u : ℝ → C(X, ℝ)}

local notation "n" => Fintype.card ι

/-- Integrate the generator on the open interval. No derivative at
the initial time is required. -/
theorem HeatPath.mass (h : b.HeatPath u) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {s : ℝ} (hs : 0 < s) :
    (∫ x, u s x ∂b.probability ν) = ∫ x, u 0 x ∂b.probability ν := by
  symm
  refine TimeIntegral.integral_eq_of_speed (u := fun t => u t) hs
    (h.cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    ?_ (fun t ht x => (h.time t ht.1 x).differentiableAt) ?_
  · refine ((continuousOn_const (c := (2 : ℝ))).mul
      (h.laplace.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl))).congr ?_
    exact fun p hp => (h.time p.1 hp.1.1 p.2).deriv
  · intro t ht
    have eq : TimeIntegral.speed (fun r => u r) t = fun x => 2 * b.laplacian (u t) x :=
      funext fun x => (h.time t ht.1 x).deriv
    rw [eq, integral_const_mul, b.mean_lap w ν (h.space t ht.1), mul_zero]

/-- The fixed chart density and chart Lipschitz constants give
a lower volume bound at every scale up to one. -/
theorem BackgroundDistance.ball_measure (hd : b.BackgroundDistance)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
      r ^ (2*n) ≤ M * (b.probability ν).real (closedBall x (D*r)) := by
  have atlas := a.ballRefinement_unit
  obtain ⟨M,hM,mass⟩ := b.onBalls.chart_ball_measure ν atlas.inside
  choose K lip using fun i => b.onBalls.chartDistance_le_on (convex_closedBall 0 1)
    (isCompact_closedBall _ _) (atlas.inside i)
  let L : ℝ := ↑(Finset.univ.sup K)
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  refine ⟨M,2*L,hM,mul_nonneg zero_le_two hL,fun x r hr small => ?_⟩
  obtain ⟨i,y,hy,rfl⟩ := atlas.cover x
  let z := (1-r) • y
  have inside : ball z r ⊆ ball 0 1 := by
    apply ball_subset_ball'
    unfold z
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr small)]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr small) (mem_ball_zero_iff.mp hy).le]
  have shift : dist y z ≤ r := by
    rw [dist_eq_norm, show y - z = r • y by simp [z,sub_smul],
      norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hy).le
  rw [← a.ballRechart.probability b ν]
  apply mass i z r hr inside _ measurableSet_closedBall
  intro v hv
  rw [mem_closedBall, dist_comm, ← Chain.distance_eq (hd.onBalls _ _)]
  refine (lip i y (ball_subset_closedBall hy) v (ball_subset_closedBall (inside hv))).trans ?_
  have hk : (K i : ℝ) ≤ L := NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
  have distBound := (dist_triangle_right y v z).trans (add_le_add shift (mem_ball.mp hv).le)
  exact (mul_le_mul hk distBound dist_nonneg hL).trans_eq (by ring)

omit [Fintype κ] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem RicciLower.mono {K L : ℝ} (low : b.RicciLower K) (le : K ≤ L) : b.RicciLower L := by
  intro i y hy
  have pos : (b.metric i y).PosSemidef := (b.positive i y hy).posSemidef
  have nn : (0:ℂ) ≤ ↑(L-K) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr le,rfl⟩
  have sum := (low i y hy).add (pos.smul nn)
  rwa [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel] at sum

variable (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

/-- The constant is chosen before the initial function, observation
point and time. The volume in the L¹ norm is the background probability. -/
theorem background_heat_bound [ConnectedSpace X] (hd : b.BackgroundDistance) (hb : b.Smooth)
    (ref : b.RealHarnackAt) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → C(X, ℝ), b.HeatPath u → (∀ x, 0 ≤ u 0 x) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x, u s x ≤ C / s^n * (∫ y, u 0 y ∂b.probability ν) := by
  obtain ⟨K,hK,curv⟩ := b.chartRicci_bounds b
  have lower : b.RicciLower K := fun i y hy => (curv i y hy).1
  obtain ⟨M,D,hM,hD,vol⟩ := hd.ball_measure ν
  let H := scaledFactor (2*n) (4*K) D
  have hH : 0 < H := scaledFactor_pos _ _ _
  refine ⟨M*H,mul_pos hM hH,fun u heat pos s hs le x => ?_⟩
  have nonneg {t} (ht : 0 ≤ t) := heat.nonneg pos ht
  have low : b.RicciLower (4*K / (4*s)) := by
    rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact lower.mono ((le_div_iff₀ hs).mpr (mul_le_of_le_one_right hK le))
  have bound (y) (hy : y ∈ closedBall x (D * Real.sqrt s)) :
      u s x ≤ H * u (2*s) y := by
    have hr : b.chartDistance x y / Real.sqrt (4*s) ≤ D := by
      rw [chartDistance, Chain.distance_eq (hd x y), dist_comm]
      exact (div_le_iff₀ (by positivity)).mpr ((mem_closedBall.mp hy).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hD))
    have cmp := ref.liYau.rescale inferInstance hb.metricRegular
      (mul_nonneg (by norm_num) hK) (by positivity : 0 < 4*s) low heat.toHeatEvolution
      (fun _ ht => nonneg ht.le) hr
    rw [show 4*s/4 = s by ring, show 4*s/2 = 2*s by ring] at cmp
    exact cmp
  have hi : Integrable (fun y => H * u (2*s) y) (b.probability ν) :=
    (continuous_const.mul (u (2*s)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have mass := (setIntegral_mono_on (integrable_const (u s x)).integrableOn
    hi.integrableOn measurableSet_closedBall bound).trans
    (setIntegral_le_integral hi (ae_of_all _ fun y =>
      mul_nonneg hH.le (nonneg (by positivity : 0 ≤ 2*s) y)))
  rw [setIntegral_const, smul_eq_mul, integral_const_mul,
    heat.mass w ν (by positivity : 0 < 2*s)] at mass
  have size := vol x _ (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr le)
  rw [pow_mul, Real.sq_sqrt hs.le] at size
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs _), mul_comm (u s x), mul_assoc M]
  exact (mul_le_mul_of_nonneg_right size (nonneg hs.le x)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mass hM.le)

/-- Riemann surfaces have the required inverse-time smoothing rate. -/
theorem curve_heat_bound [ConnectedSpace X] (hd : b.BackgroundDistance) (hb : b.Smooth)
    (one : n = 1) (ref : b.RealHarnackAt) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → C(X, ℝ), b.HeatPath u → (∀ x, 0 ≤ u 0 x) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x, u s x ≤ C / s * (∫ y, u 0 y ∂b.probability ν) := by
  simpa only [one, pow_one] using background_heat_bound w ν hd hb ref

end Kahler.ComplexCover.Potential
