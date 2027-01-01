module

public import PCF.Convergence.ReferenceChart
public import Kahler.CompactObservation

/-! # Smallness in fixed coordinates around a reference point

Pointwise observations suffice on the compact family. Its image in
the product topology is closed, even if the state space is not first
countable. The reference itself need not belong to that family.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set Filter
open scoped Topology

variable {H X : Type*} [TopologicalSpace H] {K : Set H} {f : H → X → ℝ}

variable {E : Type*} [NormedAddCommGroup E] {u : H → E} {l : H}

/-- Promote a uniform displacement of observations to small coordinate
distance from an arbitrary reference. -/
theorem small_on_compact_at (compact : IsCompact K)
    (cont : ∀ x, ContinuousOn (fun h => f h x) K) (hu : Continuous u)
    (same : ∀ h, (∀ x, f h x = f l x) → u h = u l) {η : ℝ} (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ h ∈ K, (∀ x, |f h x - f l x| ≤ d) → distanceAt u l h < η := by
  refine Kahler.small_on_compact_of_zero (f := fun h x => f h x - f l x) compact
    (fun x => (cont x).sub continuousOn_const) (hu.sub continuous_const).norm ?_ he
  intro h _ eq
  change ‖u h - u l‖ = 0
  rw [same h (fun x => sub_eq_zero.mp (eq x)), sub_self, norm_zero]

/-- The induced topology supplies a closed coordinate ball inside
each neighbourhood. No injectivity of the coordinate map is needed. -/
theorem small_of_coord_at (top : Topology.IsInducing u) {U : Set H} (mem : U ∈ 𝓝 l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, distanceAt u l h ≤ ε → h ∈ U := by
  rw [top.nhds_eq_comap l] at mem
  obtain ⟨ε,he,sub⟩ := (Metric.nhds_basis_closedBall.comap u).mem_iff.mp mem
  refine ⟨ε,he,fun h small => sub ?_⟩
  rwa [mem_preimage, Metric.mem_closedBall, dist_eq_norm]

/-- The reference need not belong to the closed set on which an error
term is continuous. At points outside the set the assertion is vacuous. -/
theorem small_on_closed_at (top : Topology.IsInducing u) (closed : IsClosed K)
    {D : H → ℝ} (cont : ContinuousOn D K) (zero : l ∈ K → D l = 0)
    {η : ℝ} (pos : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ K, distanceAt u l h ≤ ε → D h ≤ η := by
  by_cases hl : l ∈ K
  · have near := (cont l hl).preimage_mem_nhdsWithin (Iio_mem_nhds ((zero hl).trans_lt pos))
    obtain ⟨W,hw,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
    obtain ⟨ε,he,mem⟩ := small_of_coord_at top hw
    exact ⟨ε,he,fun h hk hh => le_of_lt (inc (a := h) ⟨mem h hh,hk⟩)⟩
  · obtain ⟨ε,he,mem⟩ := small_of_coord_at top (closed.isOpen_compl.mem_nhds hl)
    exact ⟨ε,he,fun h hk hh => (mem h hh hk).elim⟩

omit [TopologicalSpace H] in
/-- Strong coordinate closeness controls the potential in the fixed
representative. The evaluation cost includes the weak inclusion. -/
theorem Realization.small_potential {F : Type*} [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [CompactSpace X]
    {m : Model H X} {A : PCF.ParabolicTheory.Operator E F} (r : Realization m A)
    (ev : Continuous r.ev) (l : H) {d : ℝ} (pos : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h, distanceAt r.coord l h ≤ ε →
      ∀ x, |m.potential h x - m.potential l x| ≤ d := by
  obtain ⟨M,cap⟩ := isCompact_univ.exists_bound_of_continuousOn ev.continuousOn
  let C := max 1 M * (‖A.ι‖ + 1)
  have hc : 0 < C := mul_pos (one_pos.trans_le (le_max_left _ _)) (by positivity)
  refine ⟨d/C,div_pos pos hc,fun h small x => ?_⟩
  rw [← r.potential, ← r.potential, ← map_sub, ← map_sub, ← Real.norm_eq_abs]
  have bound : ‖(r.ev x).comp A.ι‖ ≤ C :=
    ((r.ev x).opNorm_comp_le A.ι).trans (mul_le_mul
      ((cap x (mem_univ _)).trans (le_max_right _ _)) (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  exact (((r.ev x).comp A.ι).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans ((le_div_iff₀' hc).mp small))

end PCF.Flow.ParabolicTheory
