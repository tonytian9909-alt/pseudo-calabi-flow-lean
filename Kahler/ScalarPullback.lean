module

public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Scalar pullbacks on represented Banach spaces

Bounded point evaluations determine the graph of each pullback. Stability
in both directions therefore gives a continuous linear equivalence without
any topology on the set of points or a prior bound on composition.
-/
@[expose] public section
noncomputable section
namespace Kahler

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (ev : X → E →L[ℝ] ℝ)

/-- Every scalar function represented in the space remains representable
after precomposition with the given permutation of points. -/
def StableUnder (σ : X ≃ X) : Prop :=
  ∀ v, ∃ w, ∀ x, ev x w = ev (σ x) v

variable [CompleteSpace E] (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
  (σ : X ≃ X) (hf : StableUnder ev σ) (hi : StableUnder ev σ.symm)

/-- Precomposition with a fixed change of variables. The closed graph
theorem supplies continuity and the open mapping theorem handles the inverse. -/
def scalarPullback : E ≃L[ℝ] E := by
  let T : E ≃ₗ[ℝ] E :=
    { toFun := fun v => (hf v).choose
      invFun := fun v => (hi v).choose
      left_inv := fun v => sep _ _ fun x => by
        rw [(hi _).choose_spec, (hf _).choose_spec, σ.apply_symm_apply]
      right_inv := fun v => sep _ _ fun x => by
        rw [(hf _).choose_spec, (hi _).choose_spec, σ.symm_apply_apply]
      map_add' := fun u v => sep _ _ fun x => by
        rw [(hf _).choose_spec, map_add, map_add, (hf _).choose_spec, (hf _).choose_spec]
      map_smul' := fun c v => sep _ _ fun x => by
        rw [(hf _).choose_spec, map_smul, map_smul, (hf _).choose_spec]
        rfl }
  apply T.toContinuousLinearEquivOfContinuous
  refine T.toLinearMap.continuous_of_seq_closed_graph fun v u w h hw => sep _ _ fun x => ?_
  have e : ev x ∘ (T.toLinearMap ∘ v) = ev (σ x) ∘ v :=
    funext fun n => (hf (v n)).choose_spec x
  have lim := ((ev x).continuous.tendsto w).comp hw
  rw [e] at lim
  exact (tendsto_nhds_unique lim (((ev (σ x)).continuous.tendsto u).comp h)).trans
    ((hf u).choose_spec x).symm

@[simp] theorem scalarPullback_apply (v : E) (x : X) :
    ev x (scalarPullback ev sep σ hf hi v) = ev (σ x) v :=
  (hf v).choose_spec x

@[simp] theorem scalarPullback_symm_apply (v : E) (x : X) :
    ev x ((scalarPullback ev sep σ hf hi).symm v) = ev (σ.symm x) v :=
  (hi v).choose_spec x

end Kahler
