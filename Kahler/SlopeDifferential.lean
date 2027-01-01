module

public import Kahler.LocalSlope
public import Kahler.CurveStep
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! # Chart differentials under a pointwise slope bound

We use the straight segment with its actual initial speed to recover the
sharp differential bound. A pointwise slope controls increments only with
one endpoint fixed. To use Rademacher's theorem we first propagate these
increments along a segment by continuous induction.
-/

@[expose] public section
namespace Kahler
open Set Filter Metric
open scoped Topology NNReal

/-- On a convex set a common bound for increments at each fixed point
implies a two-point Lipschitz bound, even for nonuniform neighborhoods. -/
theorem lipschitzOnWith_of_pointwise {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PseudoMetricSpace Y] {S : Set V} {f : V → Y} {L : ℝ≥0}
    (cv : Convex ℝ S) (hf : ContinuousOn f S)
    (bound : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, dist (f x) (f y) ≤ L * dist x y) :
    LipschitzOnWith L f S := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  let p := fun t : ℝ => x + t • (y-x)
  have cp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have inside : MapsTo p (Icc 0 1) S := fun _ ht => cv.add_smul_sub_mem hx hy ht
  let T := {t : ℝ | dist (f x) (f (p t)) ≤ L * (t * ‖y-x‖)}
  have closed : IsClosed (T ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le
      ((continuous_const.dist continuous_id).comp_continuousOn (hf.comp cp.continuousOn inside))
      ((continuous_const.mul (continuous_id.mul continuous_const)).continuousOn)
  have start : 0 ∈ T := by simp [T, p]
  have move : ∀ t ∈ T ∩ Ico 0 1, T ∈ 𝓝[>] t := by
    rintro t ⟨ht,hab⟩
    have path : Tendsto p (𝓝[>] t) (𝓝[S] (p t)) :=
      (cp.continuousWithinAt.tendsto_nhdsWithin
        (inside.mono_left (Icc_subset_Icc_left hab.1))).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab.2))
    have h := path.eventually (bound _ (inside (mem_Icc_of_Ico hab)))
    filter_upwards [h, self_mem_nhdsWithin] with s hs hts
    have d : dist (p t) (p s) = (s-t) * ‖y-x‖ := by
      dsimp only [p]
      rw [dist_comm, dist_add_left, dist_eq_norm_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hts)]
    change dist (f x) (f (p t)) ≤ L * (t * ‖y-x‖) at ht
    change dist (f x) (f (p s)) ≤ L * (s * ‖y-x‖)
    refine (dist_triangle _ _ _).trans ((add_le_add ht hs).trans_eq ?_)
    rw [d]
    ring
  have last := closed.Icc_subset_of_forall_mem_nhdsWithin start move (right_mem_Icc.mpr zero_le_one)
  simpa [T, p, ← dist_eq_norm_sub, dist_comm y x] using last

namespace ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l : ℝ} {z g : X → ℝ}
  {i : κ} {y : ι → ℂ}

local notation "E" => ι → ℂ

/-- An upper first-order estimate for the chain distance. This needs no
global connectedness or uniform ellipticity. -/
theorem chartDistance_direction (hy : y ∈ (a.e i).source) (v : E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, k.chartDistance (a.e i y) (a.e i (y + t • v)) ≤
      |t| * (k.speed i y v + ε) :=
  k.chartDistance_velocity hy tendsto_id tendsto_const_nhds (lt_add_of_pos_right _ he)

/-- A local slope relative to a scaled chart distance bounds the real
differential in every direction with no loss of constant. -/
theorem slope_differential (nn : ∀ x, 0 ≤ g x)
    (slope : SlopeBound (fun x y => l * k.chartDistance x y) z g) (hl : 0 < l)
    (hy : y ∈ (a.e i).source) (hd : DifferentiableAt ℝ (z ∘ a.e i) y) (v : E) :
    |fderiv ℝ (z ∘ a.e i) y v| ≤ l * g (a.e i y) * k.speed i y v := by
  have lim : Tendsto (fun ε : ℝ => l * (g (a.e i y) + ε) * (k.speed i y v + ε))
      (𝓝[>] 0) (𝓝 (l * g (a.e i y) * k.speed i y v)) := by
    have c : Continuous (fun ε : ℝ => l * (g (a.e i y) + ε) * (k.speed i y v + ε)) := by
      fun_prop
    simpa only [add_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  have path : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
    have c : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using c.tendsto 0
  have inc := (((a.e i).continuousAt hy).tendsto.comp path).eventually
    (slope (a.e i y) ε he)
  apply le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.abs
  filter_upwards [inc.filter_mono nhdsWithin_le_nhds,
    (k.chartDistance_direction hy v he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hdist hne
  change t ≠ 0 at hne
  rw [smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdist hl.le) (add_nonneg (nn _) (le_of_lt he))).trans_eq ?_)
  ring

/-- Uniform comparison of chart distance with the ambient norm on a
compact convex subset of the chart. -/
theorem chartDistance_le_on {S : Set (E)} (cv : Convex ℝ S) (compact : IsCompact S)
    (sub : S ⊆ (a.e i).source) :
    ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S,
      k.chartDistance (a.e i x) (a.e i y) ≤ K * dist x y := by
  have cont : ContinuousOn (fun p : (E) × (E) => k.speed i p.1 p.2)
      (S ×ˢ sphere 0 1) := fun p hp =>
    (k.continuousAt_speed (sub hp.1) p.2).continuousWithinAt
  obtain ⟨B,hB⟩ := (compact.prod (isCompact_sphere 0 1)).bddAbove_image cont
  have le (x) (hx : x ∈ S) (v : E) : k.speed i x v ≤ B.toNNReal * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv, speed]
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
    have h : k.speed i x (‖v‖⁻¹ • v) ≤ B :=
      hB (mem_image_of_mem _ (mk_mem_prod hx hu))
    rw [speed_smul, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hv)] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) (norm_nonneg _))
  refine ⟨B.toNNReal, fun x hx y hy => ?_⟩
  refine (Chain.edge (mul_nonneg (NNReal.coe_nonneg B.toNNReal) dist_nonneg)
    (w := k.step) ?_).distance_le
  refine ⟨i, x, y-x, rfl, by rw [add_sub_cancel], fun t ht => ?_⟩
  have mem := cv.add_smul_sub_mem hx hy ht
  refine ⟨sub mem, ?_⟩
  rw [← k.speed_sq (sub mem), dist_comm x y, dist_eq_norm_sub]
  exact pow_le_pow_left₀ (k.speed_nonneg _ _ _) (le _ mem _) 2

/-- The pullback is locally Lipschitz in the ordinary norm of the chart.
The constants chosen here are used only for local regularity. -/
theorem slope_locallyLipschitzOn (hz : Continuous z) (hg : Continuous g)
    (nn : ∀ x, 0 ≤ g x) (slope : SlopeBound (fun x y => l * k.chartDistance x y) z g)
    (hl : 0 < l) (i : κ) : LocallyLipschitzOn (a.e i).source (z ∘ a.e i) := by
  intro x hx
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((a.e i).open_source.mem_nhds hx)
  have compact := isCompact_closedBall x r
  have cv := convex_closedBall x r
  obtain ⟨K,hK⟩ := k.chartDistance_le_on cv compact sub
  have ce := (a.e i).continuousOn.mono sub
  obtain ⟨G,hG⟩ := compact.bddAbove_image (hg.comp_continuousOn ce)
  refine ⟨((G+1) * (l*K)).toNNReal, closedBall x r,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
    lipschitzOnWith_of_pointwise cv (hz.comp_continuousOn ce) ?_⟩
  intro y hy
  filter_upwards [(ce y hy).eventually (slope (a.e i y) 1 one_pos),self_mem_nhdsWithin]
    with w hw hw'
  rw [Real.dist_eq, abs_sub_comm]
  have gy : g (a.e i y) ≤ G := hG (mem_image_of_mem _ hy)
  refine hw.trans ?_
  calc
    _ ≤ (g (a.e i y) + 1) * (l * (K * dist y w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK y hy w hw') hl.le)
        (add_nonneg (nn _) zero_le_one)
    _ = ((g (a.e i y) + 1) * (l*K)) * dist y w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (add_le_add_left gy 1) (mul_nonneg hl.le K.coe_nonneg)).trans
        (Real.le_coe_toNNReal _)) dist_nonneg

end ComplexCover.Potential
end Kahler
