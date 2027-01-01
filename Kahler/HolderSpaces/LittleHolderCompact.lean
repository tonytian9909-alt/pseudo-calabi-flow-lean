module

public import Kahler.HolderSpaces.LittleGap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Compactness across a strict Hölder exponent gap

Use the pointwise topology on uniformly bounded Hölder functions. Their
common modulus makes evaluation jointly continuous. The exponent gap
then gives joint continuity of the lower normalized increments as well.
No little Hölder condition at the higher exponent is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Metric Set

variable {X B : Type*} [MetricSpace X] [NormedAddCommGroup B] {α β R : ℝ}

theorem continuous_of_pointwise_holder {A : Type*} [TopologicalSpace A] {f : A → X → B}
    (ha : 0 < α) (hf : ∀ x, Continuous (fun a => f a x))
    (bound : ∀ a x y, ‖f a x - f a y‖ ≤ R * dist x y ^ α) :
    Continuous (fun z : A × X => f z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a,x⟩
  have c : Continuous (fun z : A × X =>
      R * dist z.2 x ^ α + dist (f z.1 x) (f a x)) :=
    (continuous_const.mul ((continuous_snd.dist continuous_const).rpow_const
      (fun _ => .inr ha.le))).add (((hf x).comp continuous_fst).dist continuous_const)
  have lim := c.tendsto (a,x)
  simp only [dist_self, Real.zero_rpow ha.ne', mul_zero, add_zero] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) lim
  exact (dist_triangle _ (f z.1 x) _).trans
    (add_le_add (by rw [dist_eq_norm]; exact bound z.1 z.2 x) le_rfl)

variable [CompactSpace X] [NormedSpace ℝ B]

theorem compact_holder [ProperSpace B] (hb : 0 < β) (gap : β < α) (R : ℝ) :
    IsCompact {u : Space β X B |
      (∀ x y, ‖ev x u - ev y u‖ ≤ R * dist x y ^ α) ∧ ∀ x, ‖ev x u‖ ≤ R} := by
  let S := {f : X → B | (∀ x y, ‖f x - f y‖ ≤ R * dist x y ^ α) ∧
    ∀ x, f x ∈ closedBall 0 R}
  have hc : IsClosed {f : X → B | ∀ x y, ‖f x - f y‖ ≤ R * dist x y ^ α} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).norm continuous_const
  have hs : IsCompact S :=
    (isCompact_pi_infinite (fun _ : X => isCompact_closedBall (0 : B) R)).inter_left hc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have h : Continuous (fun z : S × X => z.1.val z.2) :=
    continuous_of_pointwise_holder (f := fun f : S => f.val) (R := R) (hb.trans gap)
      (fun x => (continuous_apply x).comp continuous_subtypeVal) fun f => f.property.1
  have q := continuous_quotient_of_gap (f := fun f : S => f.val) (M := R) hb gap h
    fun f => f.property.1
  let L : S → Space β X B := fun f => lift f.val
    (h.comp ((continuous_const (y := f)).prodMk continuous_id))
    (q.comp ((continuous_const (y := f)).prodMk continuous_id))
  have cont : Continuous L := continuous_iff.mpr ⟨h,q⟩
  convert isCompact_range cont using 1
  ext u
  constructor
  · rintro ⟨bound, cap⟩
    exact ⟨⟨forget u,bound,fun x => mem_closedBall_zero_iff.mpr (cap x)⟩,sep _ _ fun _ => rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.property.1, fun x => mem_closedBall_zero_iff.mp (f.property.2 x)⟩

theorem lower_increments (hb : 0 < β) (gap : β < α) (u : Space α X B) :
    Continuous (quotient β (forget u)) := by
  have h := continuous_quotient_of_gap (A := Unit) (f := fun _ => forget u)
    (M := ‖u‖) hb gap ((forget u).continuous.comp continuous_snd)
    (fun _ x y => (norm_sub_le u x y).trans_eq (mul_comm _ _))
  exact h.comp ((continuous_const (y := ())).prodMk continuous_id)

def weaken (hb : 0 < β) (gap : β < α) : Space α X B →ₗ[ℝ] Space β X B where
  toFun u := lift (forget u) (forget u).continuous (lower_increments hb gap u)
  map_add' _ _ := sep _ _ fun _ => rfl
  map_smul' _ _ := sep _ _ fun _ => rfl

@[simp] theorem ev_weaken (hb : 0 < β) (gap : β < α) (u : Space α X B) (x : X) :
    ev x (weaken hb gap u) = ev x u := rfl

@[simp] theorem forget_weaken (hb : 0 < β) (gap : β < α) (u : Space α X B) :
    forget (weaken hb gap u) = forget u := rfl

theorem compact_weaken [ProperSpace B] (hb : 0 < β) (gap : β < α) :
    IsCompactOperator (weaken (X := X) (B := B) hb gap) := by
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨closedBall 0 1, closedBall_mem_nhds _ zero_lt_one, _, compact_holder hb gap 1, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have small := mem_closedBall_zero_iff.mp hu
  refine ⟨fun x y => ?_,fun x => (norm_ev_le u x).trans small⟩
  rw [ev_weaken, ev_weaken, one_mul]
  exact (norm_sub_le u x y).trans
    (mul_le_of_le_one_right (Real.rpow_nonneg dist_nonneg _) small)

end Kahler.Little
