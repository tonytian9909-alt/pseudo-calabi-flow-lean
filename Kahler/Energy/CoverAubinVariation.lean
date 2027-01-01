module

public import Kahler.Energy.CoverAubinDensity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiating the Ricci primitive in the direction of a path

The starting potential is frozen at time t. In a difference quotient,
only the potential increment needs division by the time step. The
moving density in the remaining factor just converges. We use dominated
convergence first on the manifold and then on the unit segment.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set MeasureTheory Filter
open scoped Topology

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {I : Set ℝ} {t : ℝ}

namespace TimeIntegral

theorem slope_bound {f g : ℝ → M → ℝ} (op : IsOpen I) (ht : t ∈ I)
    (c : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (d : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => f s x) (g r x) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[≠] t, ∀ x, |(f r x - f t x) / (r - t)| ≤ C := by
  obtain ⟨ε, he, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds ht)
  obtain ⟨B, hb⟩ := ((isCompact_closedBall t ε).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (c.mono (prod_mono sub Subset.rfl))
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t he),
    self_mem_nhdsWithin] with r hr ne
  intro x
  have h := (convex_closedBall t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s x) (f' := fun s => g s x)
    (fun s hs => (d s (sub hs) x).hasDerivWithinAt)
    (fun s hs => hb (s, x) ⟨hs, mem_univ _⟩) (Metric.mem_closedBall_self he.le) hr
  simp only [Real.norm_eq_abs] at h
  rw [abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mpr h).trans (le_max_left _ _)

theorem integral_product_tendsto [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {q : ℝ → M → ℝ} {g : M → ℝ} {ρ : ℝ → M → ℝ}
    (op : IsOpen I) (ht : t ∈ I) (c : ContinuousOn (Function.uncurry ρ) (I ×ˢ univ))
    (cq : ∀ r, Continuous (q r)) (h : ∀ x, Tendsto (fun r => q r x) (𝓝[≠] t) (𝓝 (g x)))
    {B : ℝ} (bound : ∀ᶠ r in 𝓝[≠] t, ∀ x, |q r x| ≤ B) :
    Tendsto (fun r => ∫ x, q r x * ρ r x ∂μ) (𝓝[≠] t) (𝓝 (∫ x, g x * ρ t x ∂μ)) := by
  obtain ⟨K, hk, hti, sub⟩ := exists_compact_subset op ht
  obtain ⟨D, hd⟩ := (hk.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (c.mono (prod_mono sub Subset.rfl))
  have near : ∀ᶠ r in 𝓝[≠] t, r ∈ K :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hti)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * D) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [near] with r hr
    exact ((cq r).mul (slice c (sub hr))).aestronglyMeasurable
  · filter_upwards [near, bound] with r hr br
    apply ae_of_all
    intro x
    rw [norm_mul]
    have e : ‖q r x‖ ≤ B := by rw [Real.norm_eq_abs]; exact br x
    exact mul_le_mul e (hd (r,x) ⟨hr, mem_univ _⟩) (norm_nonneg _) ((norm_nonneg _).trans e)
  · have a : ContinuousAt (fun r => ρ r x) t :=
      (c.comp (f := fun r => (r,x)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr => ⟨hr, mem_univ _⟩)).continuousAt (op.mem_nhds ht)
    exact (h x).mul (a.tendsto.mono_left nhdsWithin_le_nhds)

end TimeIntegral

namespace ComplexCover.Potential
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ M} {b : a.Potential}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
section Continuity
variable {T : Type*} [TopologicalSpace T] {I : Set T}
  {v : T → a.Potential} {φ : T → M → ℝ}
  (rep : ∀ r, b.Represents (v r) (φ r))
  {E : T → ℝ}
  (diff : ∀ t r, E r - E t = b.ricciPrimitive ν (v t) (v r) (φ r - φ t))
include w rep diff

/-- Endpoint continuity in the uniform topology of the potentials.
This uses no time derivatives and no convergence of the metrics. -/
theorem ricciPrimitive_continuous (c : ContinuousOn (Function.uncurry φ) (I ×ˢ univ)) :
    ContinuousOn E I := by
  obtain ⟨L, _, ric⟩ := b.uniform_traceRicci
  let F : C(I × M, ℝ) := ⟨fun p => φ p.1 p.2,
    c.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have cont : Continuous (fun r : I =>
      L * (Fintype.card ι : ℝ) * dist (F.curry r) (F.curry t)) :=
    continuous_const.mul (F.curry.continuous.dist continuous_const)
  have eq : L * (Fintype.card ι : ℝ) * dist (F.curry t) (F.curry t) = 0 := by simp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (cont.tendsto t) ε he] with r h
  rw [eq, Real.dist_eq, sub_zero] at h
  change dist (E r) (E t) < _
  rw [Real.dist_eq, diff]
  refine ((rep t).ricciPrimitive_lipschitz w ν (rep r) ric dist_nonneg
    (fun x => ?_)).trans_lt ((le_abs_self _).trans_lt h)
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.curry r) (g := F.curry t) x

end Continuity

variable  {v : ℝ → a.Potential} {φ : ℝ → M → ℝ}
  (rep : ∀ r, b.Represents (v r) (φ r))
  {E : ℝ → ℝ}
  (diff : ∀ t r, E r - E t = b.ricciPrimitive ν (v t) (v r) (φ r - φ t))
include w rep diff

theorem ricciPrimitive_deriv {g : ℝ → M → ℝ} (op : IsOpen I) (ht : t ∈ I)
    (joint : ∀ i, ContDiffOn ℝ 4 (fun p : ℝ × (ι → ℂ) => (v p.1).v i p.2)
      (I ×ˢ (a.e i).source))
    (c : ContinuousOn (Function.uncurry g) (I ×ˢ univ))
    (d : ∀ r ∈ I, ∀ x, HasDerivAt (fun s => φ s x) (g r x) r) :
    HasDerivAt E (∫ x, g t x * (b.frame (v t) x).traceRicci ∂(v t).probability ν) t := by
  let q (r : ℝ) (x : M) := (φ r x - φ t x) / (r - t)
  let z (r s : ℝ) := (v t).segment (v r) s
  let F (r s : ℝ) := ∫ x, q r x * (b.frame (z r s) x).traceRicci ∂(z r s).probability ν
  let L := ∫ x, g t x * (b.frame (v t) x).traceRicci ∂(v t).probability ν
  have cp (r) : Continuous (φ r) :=
    a.continuous_test fun i => ((rep r).smooth i).of_le (by norm_num)
  have cq (r) : Continuous (q r) := ((cp _).sub (cp _)).div_const _
  have es (r) : slope E t r = ∫ s in (0:ℝ)..1, F r s := by
    rw [slope_def_field, diff, ricciPrimitive, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [F]
    rw [← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    exact mul_div_right_comm _ _ _
  have hq (x) : Tendsto (fun r => q r x) (𝓝[≠] t) (𝓝 (g t x)) := by
    simpa only [q, funext (slope_def_field (fun s => φ s x) t)] using
      hasDerivAt_iff_tendsto_slope.mp (d t ht x)
  obtain ⟨B, hb, bound⟩ := TimeIntegral.slope_bound op ht c d
  obtain ⟨A, _, ric⟩ := b.uniform_traceRicci
  have lim (s : ℝ) (hs : s ∈ Icc 0 1) : Tendsto (fun r => F r s) (𝓝[≠] t) (𝓝 L) := by
    have ct := b.ricciDensity_path (v t) v op joint hs
    have p := TimeIntegral.integral_product_tendsto (μ := b.probability ν)
      op ht ct cq hq bound
    have e (r) := ((rep t).between (rep r) hs).ricci_integral w ν (q r)
    unfold L F z
    simp_rw [e, (rep t).ricci_integral w ν]
    simpa only [segment_same _ hs] using p
  rw [hasDerivAt_iff_tendsto_slope, funext es]
  have final : L = ∫ _s in (0:ℝ)..1, L := by simp
  change Tendsto _ _ (𝓝 L)
  rw [final]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => A * (Fintype.card ι : ℝ) * B) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun r =>
      (((rep t).ricci_integral_continuous w ν (rep r) (cq r)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [bound] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((rep t).between (rep r) (Ioc_subset_Icc_self hs)).ricci_test_bound w ν ric hb hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact lim s (Ioc_subset_Icc_self hs)

end ComplexCover.Potential
end Kahler
