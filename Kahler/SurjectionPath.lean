module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Linarith

/-! # Method of continuity with a compact lower order term

The operator family is continuous in operator norm. The a priori estimate may
have a different constant at each parameter, even when the parameter set is
not compact. Injectivity is needed to remove the compact term.
-/

@[expose] public section
namespace Kahler
open Function Set Filter Metric
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Separate the image of the unit sphere under `(T,K)` from the compact
set `{0} × closure (K '' closedBall 0 1)`. -/
theorem lower_bound_of_compact_estimate [CompleteSpace E] {T : E →L[ℝ] F} {K : E →L[ℝ] G}
    (compact : IsCompactOperator K) (inj : Injective T) {C : ℝ} (hc : 0 ≤ C)
    (est : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖ := by
  have anti : AntilipschitzWith ⟨2 * C, by positivity⟩ (T.prod K) := by
    apply (T.prod K).antilipschitz_of_bound
    intro x
    change ‖x‖ ≤ 2 * C * max ‖T x‖ ‖K x‖
    refine (est x).trans ?_
    rw [mul_comm 2 C, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hc
  have closed : IsClosed ((T.prod K) '' sphere 0 1) :=
    (anti.isClosedEmbedding (T.prod K).uniformContinuous).isClosedMap _ isClosed_sphere
  obtain ⟨S, hS, sub⟩ := compact.image_closedBall_subset_compact 1
  have avoid : ∀ᶠ y : F in 𝓝 0, ∀ z ∈ S, (y, z) ∉ (T.prod K) '' sphere 0 1 := by
    apply hS.eventually_forall_of_forall_eventually
    intro z _
    apply closed.isOpen_compl.eventually_mem
    rintro ⟨x, hx, e⟩
    have hx0 : T x = 0 := congrArg Prod.fst e
    have eq := inj (hx0.trans (map_zero T).symm)
    simp [eq] at hx
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp avoid
  have bound (x : E) (hx : ‖x‖ = 1) : δ ≤ ‖T x‖ := by
    by_contra! h
    exact hb (mem_ball_zero_iff.mpr h) (K x) (sub ⟨x, by simp [hx], rfl⟩)
      ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
  refine ⟨δ, hδ, fun x => ?_⟩
  by_cases h : x = 0
  · simp [h]
  have z := bound _ (norm_smul_inv_norm (𝕜 := ℝ) h)
  rw [map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm, ← div_eq_inv_mul] at z
  exact (le_div_iff₀ (norm_pos_iff.mpr h)).mp z

/-- Solvability for a dense set of data suffices when the operator is bounded below. -/
theorem surjective_of_denseRange_of_lower_bound [CompleteSpace E] {T : E →L[ℝ] F}
    (dense : DenseRange T) {c : ℝ} (hc : 0 < c) (bound : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    Surjective T := by
  have anti : AntilipschitzWith ⟨c⁻¹, by positivity⟩ T := T.antilipschitz_of_bound fun x =>
    (le_inv_mul_iff₀ hc).mpr (bound x)
  have closed := anti.isClosed_range T.uniformContinuous
  exact range_eq_univ.mp (closed.closure_eq.symm.trans dense.closure_range)

variable [CompleteSpace F]

/-- An operator bounded below that is a norm limit of isomorphisms is
itself an isomorphism. A single sufficiently close isomorphism suffices. -/
theorem invertible_of_mem_closure_of_lower_bound {T : E →L[ℝ] F}
    (lim : T ∈ closure {S : E →L[ℝ] F | S.IsInvertible})
    {c : ℝ} (hc : 0 < c) (bound : ∀ x, c * ‖x‖ ≤ ‖T x‖) : T.IsInvertible := by
  obtain ⟨_, ⟨e, rfl⟩, near⟩ := mem_closure_iff.mp lim (c / 3) (by positivity)
  rw [dist_eq_norm] at near
  let A := T.comp e.symm.toContinuousLinearMap
  have small : ‖(1 : F →L[ℝ] F) - A‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    change ‖e x - T (e.symm (e x))‖ ≤ _
    rw [e.symm_apply_apply, norm_sub_rev]
    have hs : ‖T x - e x‖ ≤ c / 3 * ‖x‖ :=
      ((T - (e : E →L[ℝ] F)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right near.le (norm_nonneg x))
    linarith only [hs, bound x, norm_le_norm_sub_add (T x) (e x)]
  have unit : IsUnit A := by
    have one : IsUnit (1 - (1 - A)) :=
      (Units.oneSub (1 - A) (small.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))).isUnit
    rwa [sub_sub_cancel] at one
  apply (ContinuousLinearMap.isInvertible_comp_equiv (e := e.symm)).mp
  obtain ⟨a, ha⟩ := unit
  exact ⟨ContinuousLinearEquiv.ofUnit a, ha⟩

/-- Transfer bijectivity through a connected family from one parameter
where a dense set of right hand sides is solvable. -/
theorem bijective_on_of_lower_bound [CompleteSpace E] {A : Type*} [TopologicalSpace A]
    {U : Set A} {L : A → E →L[ℝ] F}
    (conn : IsPreconnected U) (cont : ContinuousOn L U)
    (lower : ∀ u ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖L u v‖)
    {u₀ : A} (base : u₀ ∈ U) (dense : DenseRange (L u₀)) :
    ∀ u ∈ U, Bijective (L u) := by
  obtain ⟨c, hp, hb⟩ := lower u₀ base
  have onto := surjective_of_denseRange_of_lower_bound dense hp hb
  have inj : Injective (L u₀) := by
    intro x y h
    have le := hb (x - y)
    rw [map_sub, h, sub_self, norm_zero] at le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right le hp))
  have start : (L u₀).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (L u₀) (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr onto), rfl⟩
  have all : L '' U ⊆ {T : E →L[ℝ] F | T.IsInvertible} := by
    refine (conn.image L cont).subset_of_closure_inter_subset
      ContinuousLinearMap.isOpen_setOfPred_isInvertible ⟨L u₀, mem_image_of_mem L base, start⟩ ?_
    rintro _ ⟨lim, u, hu, rfl⟩
    obtain ⟨c, hp, hb⟩ := lower u hu
    exact invertible_of_mem_closure_of_lower_bound lim hp hb
  exact fun u hu => ContinuousLinearMap.IsInvertible.bijective (all (mem_image_of_mem L hu))

/-- A compact error term can be removed separately at each parameter
when the corresponding operator is injective. -/
theorem bijective_on_of_compact_estimate [CompleteSpace E] {A : Type*} [TopologicalSpace A]
    {U : Set A} {L : A → E →L[ℝ] F} {K : E →L[ℝ] G}
    (conn : IsPreconnected U) (cont : ContinuousOn L U) (compact : IsCompactOperator K)
    (inj : ∀ u ∈ U, Injective (L u))
    (est : ∀ u ∈ U, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ C * (‖L u v‖ + ‖K v‖))
    {u₀ : A} (base : u₀ ∈ U) (dense : DenseRange (L u₀)) :
    ∀ u ∈ U, Bijective (L u) := by
  refine bijective_on_of_lower_bound conn cont ?_ base dense
  intro u hu
  obtain ⟨C, hc, hd⟩ := est u hu
  exact lower_bound_of_compact_estimate compact (inj u hu) hc hd

end Kahler
