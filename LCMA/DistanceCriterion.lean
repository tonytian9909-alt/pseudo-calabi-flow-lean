module

public import LCMA.ChartResolvent
public import LCMA.ModulusUpper
public import LCMA.MixedComparison
public import Mathlib.Tactic.TFAE
import Kahler.LocalTraceBarrier
import Kahler.SquaredBarrier
import Kahler.DistanceChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the uniform approximation estimate on distances

Proposition 5.9. The exponent is fixed before the family of metrics.
The only geometric input to the two changes of constants is the
background distance. In particular, the metrics need not have bounded
density ratios or even belong to the same cohomology class.

The converse uses a cut-off local potential with an affine term removed.
The maximum principle for continuous resolvent data then avoids taking
any derivatives of distance functions.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [CompactSpace X] [Nonempty X] {a : ComplexCover ι κ X}
  {b g : a.Potential} {t s C η : ℝ}

def distanceTest (x : X) : C(X, ℝ) :=
  ⟨dist x, continuous_const.dist continuous_id⟩

omit [CompactSpace X] [Nonempty X] in
@[simp] theorem distanceTest_apply (x y : X) : distanceTest x y = dist x y := rfl

namespace ChartResolvent

/-- The weighted trace Z for a metric in any cohomology class. -/
def source (b g : a.Potential) : C(X, ℝ) :=
  ⟨_, a.continuous_test (twice_trace_source b g)⟩

variable (P : ChartResolvent b g)

/-- The trace potential Aₜ Z, in its continuous representative. -/
def tracePotential (ht : 0 < t) : C(X, ℝ) := t • P.R ht (source b g)

theorem tracePotential_nonneg (ht : 0 < t) (x : X) : 0 ≤ P.tracePotential ht x := by
  have pos : 0 ≤ source b g := fun y => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => (inv_pos.mpr ((b.frame g y).pos i)).le)
  have le := P.mono ht pos
  rw [map_zero] at le
  exact mul_nonneg ht.le (le x)

/-- Fixed-constant version of Proposition 5.9(i). -/
def TraceRate (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x, |P.tracePotential ht x| ≤ C * t ^ η

/-- Fixed-constant version of Proposition 5.9(ii). -/
def ModulusRate (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ v : C(X, ℝ), ∀ x,
    |P.R ht v x - v x| ≤ C * continuousModulus v (t ^ (η / 2))

/-- Fixed-constant version of Proposition 5.9(iii). The two points are
independent, as required by the supremum over all centers. -/
def DistanceRate (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x y,
    |P.R ht (distanceTest x) y - dist x y| ≤ C * t ^ (η / 2)

/-- A signed upper bound on the Laplacian suffices at a zero of the test. -/
theorem test_at_zero (ht : 0 < t) (v : a.Test) {x : X} (center : v.val x = 0)
    {K : ℝ} (cap : ∀ y, g.laplacian v.val y ≤ K * Wedge.trace (b.frame g y).w) :
    P.R ht (testMap a v) x ≤ K * P.tracePotential ht x := by
  have major : b.lcmaTest g v ≤ K • source b g := by
    intro y
    exact (mul_le_mul_of_nonneg_left (cap y) (Real.exp_pos _).le).trans_eq (mul_left_comm _ _ _)
  have h := P.mono ht major
  rw [map_smul] at h
  have eq := P.test ht v
  change P.R ht (testMap a v - t • b.lcmaTest g v) = testMap a v at eq
  rw [map_sub, map_smul] at eq
  have val : P.R ht (testMap a v) x - t * P.R ht (b.lcmaTest g v) x = 0 :=
    (DFunLike.congr_fun eq x).trans center
  rw [sub_eq_zero.mp val]
  exact (mul_le_mul_of_nonneg_left (h x) ht.le).trans_eq (mul_left_comm _ _ _)

variable {P}

omit [CompactSpace X] [Nonempty X] in
theorem ModulusRate.distance (h : P.ModulusRate η C) (hc : 0 ≤ C) : P.DistanceRate η C := by
  intro t ht ht₁ x y
  refine (h t ht ht₁ (distanceTest x) y).trans (mul_le_mul_of_nonneg_left
    (continuousModulus_le _ (Real.rpow_nonneg ht.le _) ?_) hc)
  intro u v huv
  rw [distanceTest_apply, distanceTest_apply, dist_comm x u, dist_comm x v]
  exact (abs_dist_sub_le u v x).trans huv

/-- At the peak of Aₜ Z, test the single distance centered at that peak.
The maximum principle can be applied directly to the resolvent of H,
including the distance summand. -/
private theorem trace_at_peak (ht : 0 < t) (x : X)
    (peak : ∀ y, P.tracePotential ht y ≤ P.tracePotential ht x)
    {q B : ℝ} (hq : 0 < q) (err : ∀ y, |P.R ht (distanceTest x) y - dist x y| ≤ q)
    (v : a.Test) (center : v.val x = 0) (size : ∀ y, v.val y ≤ B)
    (lap : ∀ y, dist x y < 3*q → g.laplacian v.val y = Wedge.trace (b.frame g y).w) :
    P.tracePotential ht x ≤ 2 * B := by
  let m := P.tracePotential ht x
  let A := m / (2*q)
  have nn : 0 ≤ A := div_nonneg (P.tracePotential_nonneg ht x) (by positivity)
  have mul : A * (2*q) = m := div_mul_cancel₀ _ (by positivity)
  let H := t • source b g + shift b g t v - A • distanceTest x
  have repr (z : X) : P.R ht H z =
      P.tracePotential ht z + v.val z - A * P.R ht (distanceTest x) z := by
    unfold H
    rw [map_sub, map_add, map_smul, P.test, map_smul]
    rfl
  obtain ⟨y, high, contact⟩ := P.maximum ht H
  have le : P.R ht H y ≤ B := by
    rcases lt_or_ge (dist x y) (3*q) with near | far
    · refine contact.trans (le_trans ?_ (size y))
      change t * (Real.exp (b.ratio g y) * Wedge.trace (b.frame g y).w) +
        (v.val y - t * (Real.exp (b.ratio g y) * g.laplacian v.val y)) - A * dist x y ≤ v.val y
      rw [lap y near, add_sub_cancel]
      exact sub_le_self _ (mul_nonneg nn dist_nonneg)
    · have low : 2*q ≤ P.R ht (distanceTest x) y := by
        linarith only [far, (abs_le.mp (err y)).1]
      have cmp : P.tracePotential ht y ≤ A * P.R ht (distanceTest x) y :=
        (peak y).trans (mul.ge.trans (mul_le_mul_of_nonneg_left low nn))
      rw [repr, add_sub_right_comm]
      exact (add_le_of_nonpos_left (sub_nonpos.mpr cmp)).trans (size y)
  have cx := (abs_le.mp (err x)).2
  rw [dist_self, sub_zero] at cx
  have main := (high x).trans le
  rw [repr, center, add_zero] at main
  change m ≤ _
  change m - A * P.R ht (distanceTest x) x ≤ B at main
  linarith only [main, mul, mul_le_mul_of_nonneg_left cx nn]

/-- Compare two scales without an unweighted bound for the trace. -/
theorem trace_transfer (P : ChartResolvent b g) (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t)
    {L : ℝ} (cap : ∀ x, P.tracePotential hs x ≤ L) (x : X) :
    P.tracePotential ht x ≤ (t/s) * L := by
  have low : P.R hs (source b g) ≤ ContinuousMap.const X (L/s) := by
    intro y
    exact (le_div_iff₀' hs).mpr (cap y)
  have le := P.mono ht low
  rw [P.const] at le
  have eq : P.tracePotential ht x - P.tracePotential hs x =
      (t-s) * P.R ht (P.R hs (source b g)) x :=
    DFunLike.congr_fun (P.identity ht hs (source b g)) x
  have h : P.R ht (P.R hs (source b g)) x ≤ L/s := le x
  calc
    _ ≤ L + (t-s) * (L/s) := by
      linarith only [cap x, eq, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst)]
    _ = _ := by field_simp; ring

/-- The forward constant is 2(1 + K C), with K from the fixed quadratic
majorant. The original exponent is retained. -/
theorem trace_to_modulus (base : b.BackgroundDistance) (η : ℝ) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : a.Potential) (P : ChartResolvent b g),
      P.TraceRate η C → P.ModulusRate η D := by
  obtain ⟨K, hk, barriers⟩ := base.squared_barrier
  refine ⟨2 * (1 + K*C), by positivity, fun g P bound t ht ht₁ v x => ?_⟩
  obtain ⟨f, center, low, lap⟩ := barriers x
  have moment : P.R ht (squaredDistance x) x ≤ K * C * t ^ η := by
    have order : squaredDistance x ≤ testMap a f := low
    refine (P.mono ht order x).trans ((P.test_at_zero ht f center
      (fun y => (le_abs_self _).trans (lap g y))).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound t ht ht₁ x)) hk
  have hr := Real.rpow_pos_of_pos ht (η/2)
  have hm := continuousModulus_nonneg v (t ^ (η/2))
  have osc := base.oscillation hr hm (v := v) (fun _ _ h => le_continuousModulus v h)
  refine (modulus_of_second_moment _ (P.mono ht) (P.const ht) v hr osc x).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) zero_le_two) hm
  rw [← Real.rpow_mul_natCast ht.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ht η)).mpr moment

/-- The radius and height constants δ and B are geometric. For every t
use the same fraction s = θ t, where θ = min(1,(δ/(3C))^(2/η)).
The resulting trace constant 18 B C² / θ is independent of the metric. -/
theorem distance_to_trace (base : b.BackgroundDistance) (he : 0 < η) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : a.Potential) (P : ChartResolvent b g),
      P.DistanceRate η C → P.TraceRate η D := by
  obtain ⟨δ, B, hd, hb, barrier⟩ := base.local_trace_barrier
  let θ := min 1 ((δ / (3*C)) ^ (η/2)⁻¹)
  have hp : 0 < θ := lt_min zero_lt_one (by positivity)
  have rad : 3 * C * θ ^ (η/2) ≤ δ := by
    apply (le_div_iff₀' (by positivity : 0 < 3*C)).mp
    exact (Real.rpow_le_rpow hp.le (min_le_right _ _) (half_pos he).le).trans_eq
      (Real.rpow_inv_rpow (by positivity) (half_pos he).ne')
  refine ⟨18 * B * C^2 / θ, by positivity, fun g P bound t ht ht₁ z => ?_⟩
  let s := θ * t
  have hs : 0 < s := mul_pos hp ht
  have hst : s ≤ t := mul_le_of_le_one_left ht.le (min_le_left _ _)
  let q := C * s ^ (η/2)
  have hq : 0 < q := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have small : 3 * q ≤ δ := by
    unfold q
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le
      (mul_le_of_le_one_right hp.le ht₁) (half_pos he).le) (by positivity)) rad
  obtain ⟨x, _, peak⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (P.tracePotential hs).continuous.continuousOn
  have high (y) : P.tracePotential hs y ≤ P.tracePotential hs x := peak (mem_univ y)
  obtain ⟨v, center, size, lap⟩ := barrier x (3*q) (by positivity) small
  have cmp := trace_at_peak hs x high hq (bound s hs (hst.trans ht₁) x) v center size (lap g)
  have scale : 2 * (B * (3*q)^2) = 18 * B * C^2 * s ^ η := by
    unfold q
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hs.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num)]
    ring
  rw [scale] at cmp
  rw [abs_of_nonneg (P.tracePotential_nonneg ht z)]
  refine (P.trace_transfer ht hs hst (fun y => (high y).trans cmp) z).trans ?_
  calc
    _ ≤ (t / s) * (18 * B * C^2 * t ^ η) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst he.le) (by positivity)) (by positivity)
    _ = _ := by unfold s; field_simp

/-- Proposition 5.9 for arbitrary families, in particular for 0 < η < 1.
The argument only needs positivity of η. No condition is imposed on the
index set or on uniform ellipticity of the moving metrics. -/
theorem distanceCriterion {I : Type*} {k : I → a.Potential}
    (base : b.BackgroundDistance) (R : ∀ i, ChartResolvent b (k i)) (he : 0 < η) :
    List.TFAE [
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).TraceRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).ModulusRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).DistanceRate η C] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, hc, cap⟩
    obtain ⟨D, hd, change⟩ := trace_to_modulus base η hc
    exact ⟨D, hd, fun i => change _ (R i) (cap i)⟩
  tfae_have 2 → 3 := by
    rintro ⟨C, hc, cap⟩
    exact ⟨C, hc, fun i => (cap i).distance hc.le⟩
  tfae_have 3 → 1 := by
    rintro ⟨C, hc, cap⟩
    obtain ⟨D, hd, change⟩ := distance_to_trace base he hc
    exact ⟨D, hd, fun i => change _ (R i) (cap i)⟩
  tfae_finish

end ChartResolvent

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The criterion in the original continuous representative of the weak
LCMA resolvent. All constants are quantified before the index or scale. -/
theorem distanceCriterion {I : Type*} {k : I → b.SameClass}
    (base : b.BackgroundDistance) (p : ∀ i, SlicePoisson (k i) E Y) (he : 0 < η) :
    List.TFAE [
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x,
        |t * continuousResolvent w ν (p i) ht (weightedTrace (k i)) x| ≤ C * t ^ η,
      ∃ C : ℝ, 0 < C ∧ ∀ i, ModulusApproximation w ν (p i) η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x y,
        |continuousResolvent w ν (p i) ht (distanceTest x) y - dist x y| ≤ C * t ^ (η/2)] :=
  ChartResolvent.distanceCriterion (k := fun i => (k i).val) base
    (fun i => ChartResolvent.ofSlice w ν (p i)) he

end LCMA
