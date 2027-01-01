module

public import Kahler.HolderSpaces.JetRemainder
public import Kahler.CoordinateJet
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # Absorbing lower order chart norms

Compactness of the lower fields gives a small multiple of the domain
norm. The closed graph of the derivative on the interior identifies
the limit of any family whose values vanish uniformly.
-/
@[expose] public section
namespace Kahler
open Set Function Filter Metric
open scoped Topology

section Compact
variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Ehrling's estimate for a compact observation. It suffices that the
zero fiber of the joint graph closure has no nonzero observation. -/
theorem ehrling_of_compact {T : E →L[ℝ] Y} (ht : IsCompactOperator T) (S : E →L[ℝ] Z)
    (sep : ∀ y : Y, (y,0) ∈ closure (range (T.prod S)) → y = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖T v‖ ≤ ε * ‖v‖ + C * ‖S v‖ := by
  obtain ⟨K,hk,sub⟩ := ht.image_closedBall_subset_compact 1
  let A := K ∩ {y : Y | ε ≤ ‖y‖}
  have ha : IsCompact A := hk.inter_right (isClosed_le continuous_const continuous_norm)
  have near : ∀ᶠ z : Z in 𝓝 0, ∀ y ∈ A, (y,z) ∉ closure (range (T.prod S)) := by
    apply ha.eventually_forall_of_forall_eventually
    intro y hy
    have bad : (y,(0 : Z)) ∉ closure (range (T.prod S)) := by
      intro h
      exact he.not_ge (by simpa [sep y h] using hy.2)
    exact (continuous_snd.prodMk continuous_fst).continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem bad)
  obtain ⟨δ,hd,avoid⟩ := Metric.mem_nhds_iff.mp near
  have hc : 0 ≤ δ⁻¹ * ‖T‖ := mul_nonneg (inv_pos.mpr hd).le (norm_nonneg _)
  refine ⟨_,hc,fun v => ?_⟩
  rcases lt_or_ge ‖S v‖ (δ * ‖v‖) with small | large
  · have hv : v ≠ 0 := by intro h; simp [h] at small
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
    have hsu : ‖S u‖ < δ := by
      unfold u
      rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_lt_iff₀ (norm_pos_iff.mpr hv), mul_comm]
      exact small
    have htu : ‖T u‖ < ε := lt_of_not_ge fun h =>
      avoid (mem_ball_zero_iff.mpr hsu) (T u) ⟨sub ⟨u,by simp [hu],rfl⟩,h⟩
        (subset_closure ⟨u,rfl⟩)
    unfold u at htu
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hv), mul_comm] at htu
    exact htu.le.trans (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _)))
  refine (T.le_opNorm v).trans (le_add_of_nonneg_of_le (mul_nonneg he.le (norm_nonneg _)) ?_)
  rw [mul_comm δ⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hd).mpr large) (norm_nonneg _)

end Compact

namespace Little.Jet
variable {E W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {K : Set W} [CompactSpace ↥K] {β : ℝ}

/-- Uniform control of the value field suffices for absorbing the first
derivative, since the pair of fields stays in the closed derivative graph. -/
theorem ehrling (T : E →L[ℝ] Jet β K ℝ) (compact : IsCompactOperator (lower.comp T))
    (dense : K ⊆ closure (interior K)) (S : E →L[ℝ] Z)
    (observe : ↥K → Z →L[ℝ] ℝ) (eq : ∀ v x, ev x (T v) = observe x (S v))
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
      ‖(value (T v),first (T v))‖ ≤ ε * ‖v‖ + C * ‖S v‖ := by
  let P := (value.comp T).prod (first.comp T)
  let proj : LowerFields β K ℝ →L[ℝ] (Space β ↥K ℝ × Space β ↥K (W →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hp : IsCompactOperator P := compact.clm_comp proj
  refine ehrling_of_compact hp S ?_ ε he
  intro y hy
  have val : y.1 = 0 := by
    apply Little.sep
    intro x
    have closed : IsClosed {p : (Space β ↥K ℝ × Space β ↥K (W →L[ℝ] ℝ)) × Z |
        Little.ev x p.1.1 = observe x p.2} :=
      isClosed_eq ((Little.ev x).continuous.comp continuous_fst.fst)
        ((observe x).continuous.comp continuous_snd)
    have same : Little.ev x y.1 = observe x 0 := closure_minimal (by
      rintro _ ⟨v,rfl⟩
      exact eq v x) closed hy
    rw [same, map_zero, map_zero]
  have closed : IsClosed {p : (Space β ↥K ℝ × Space β ↥K (W →L[ℝ] ℝ)) × Z |
      HasInteriorDeriv K (forget p.1.1) (forget p.1.2)} :=
    (isClosed_hasInteriorDeriv K).preimage
      ((forget.continuous.comp continuous_fst.fst).prodMk
        (forget.continuous.comp continuous_fst.snd))
  have d : HasInteriorDeriv K (forget y.1) (forget y.2) := closure_minimal (by
    rintro _ ⟨v,rfl⟩
    exact (T v).deriv_value) closed hy
  rw [val,map_zero] at d
  refine Prod.ext val (Little.sep _ _ fun x => ?_)
  change (forget y.2) x = (forget (β := β) 0) x
  rw [d.unique .zero dense, map_zero]

end Little.Jet

namespace ComplexCover.Coordinates
open Little
variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
local notation "W" => (I → ℂ)

omit [CompleteSpace E] in
theorem chartJetMap (c : a.Coordinates ι r) {i : κ} {D : Set W}
    [CompactSpace ↥D] (sub : D ⊆ (a.e i).source) (dense : D ⊆ closure (interior D)) :
    ∃ T : E →L[ℝ] Jet r.β D ℝ, ∀ v, ∀ x : D, Jet.ev x (T v) = r.ev (a.e i x) (ι v) := by
  obtain ⟨T,ct,val⟩ := JetFamilyAt.assemble (K := D) (f := fun v z => r.ev (a.e i z) (ι v))
    (fun v _ h => c.chartJet v (sub h))
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, cont := ct },val⟩
  · intro v w
    exact Jet.sep dense _ _ fun x => by simp [val]
  · intro d v
    exact Jet.sep dense _ _ fun x => by simp [val]

theorem ehrling (c : a.Coordinates ι r) (S : F →L[ℝ] C(X,ℝ))
    (ev : ∀ f x, S f x = r.ev x f) {i : κ} {D : Set W} [CompactSpace ↥D]
    (sub : D ⊆ (a.e i).source) (dense : D ⊆ closure (interior D)) :
    ∃ P : E →L[ℝ] Space r.β ↥D ℝ, ∃ Q : E →L[ℝ] Space r.β ↥D (W →L[ℝ] ℝ),
      (∀ v, ∀ x : D, Little.ev x (P v) = S (ι v) (a.e i x)) ∧
      (∀ v, ∀ x : D, Little.ev x (Q v) = fderiv ℝ (fun z => S (ι v) (a.e i z)) x.val) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
        ‖(P v,Q v)‖ ≤ ε * ‖v‖ + C * ‖S (ι v)‖ := by
  obtain ⟨T,val⟩ := c.chartJetMap sub dense
  have reg (v : E) : ContDiffOn ℝ 2 (fun z => S (ι v) (a.e i z)) (a.e i).source := by
    simp only [ev]
    exact c.regular v i
  have eq (v : E) (x : D) : Jet.ev x (T v) = S (ι v) (a.e i x) :=
    (val v x).trans (ev _ _).symm
  refine ⟨Jet.value.comp T, Jet.first.comp T, eq, ?_, ?_⟩
  · intro v x
    exact ((T v).deriv_value.eq_fderiv dense (a.e i).open_source sub
      ((reg v).of_le (by norm_num)) (fun y => (eq v y).symm) x).symm
  have compact := Jet.compact_lower r.pos r.lt dense (a.e i).open_source sub T reg
    (fun v x => (eq v x).symm)
  exact Jet.ehrling T compact dense (S.comp ι) (fun x => ContinuousMap.evalCLM ℝ (a.e i x)) eq

end ComplexCover.Coordinates
end Kahler
