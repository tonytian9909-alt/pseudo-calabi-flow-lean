module

public import Kahler.HolderSpaces.LittleQuotient
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Little Hölder functions on a compact metric space

The second coordinate records the normalized increments, extended by
zero across the diagonal. Its continuity expresses the little Hölder
condition. The norm is the maximum of the two sup norms.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter Set
open scoped Topology NNReal

variable (β : ℝ) (X B : Type*) [MetricSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]

def graph : Submodule ℝ (C(X,B) × C(X × X,B)) where
  carrier := {p | ∀ z, p.2 z = quotient β p.1 z}
  zero_mem' := by intro z; simp [quotient]
  add_mem' := by
    intro u v hu hv z
    change u.2 z + v.2 z = _
    rw [hu z, hv z]
    simp only [quotient, Prod.fst_add, add_apply, add_sub_add_comm, smul_add]
  smul_mem' := by
    intro c u hu z
    change c • u.2 z = _
    rw [hu z]
    simp only [quotient, Prod.smul_fst, smul_apply, ← smul_sub, smul_comm c]

abbrev Space := ↥(graph β X B)

theorem closed : IsClosed (graph β X B : Set (C(X,B) × C(X × X,B))) := by
  change IsClosed {p : C(X,B) × C(X × X,B) | ∀ z, p.2 z = quotient β p.1 z}
  rw [ofPred_forall]
  refine isClosed_iInter fun z => isClosed_eq (continuous_snd.eval_const z) ?_
  exact continuous_const.smul ((continuous_fst.eval_const z.1).sub
    (continuous_fst.eval_const z.2))

instance [CompactSpace X] [CompleteSpace B] : CompleteSpace (Space β X B) :=
  (closed β X B).completeSpace_coe

variable {β X B}

def forget : Space β X B →L[ℝ] C(X,B) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph β X B).subtypeL

def increments : Space β X B →L[ℝ] C(X × X,B) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (graph β X B).subtypeL

def ev (x : X) : Space β X B →L[ℝ] B := (ContinuousMap.evalCLM ℝ x).comp forget

theorem increments_apply (u : Space β X B) (z : X × X) :
    increments u z = quotient β (forget u) z := u.property z

theorem sep (u v : Space β X B) (h : ∀ x, ev x u = ev x v) : u = v := by
  have e : forget u = forget v := ContinuousMap.ext h
  refine Subtype.ext (Prod.ext e ?_)
  change increments u = increments v
  ext z
  rw [increments_apply, increments_apply, e]

def lift (f : X → B) (hf : Continuous f) (hq : Continuous (quotient β f)) : Space β X B :=
  ⟨(⟨f,hf⟩, ⟨_,hq⟩), fun _ => rfl⟩

@[simp] theorem ev_lift (f : X → B) (hf : Continuous f) (hq : Continuous (quotient β f))
    (x : X) : ev x (lift f hf hq) = f x := rfl

variable [CompactSpace X]

theorem norm_def (u : Space β X B) : ‖u‖ = max ‖forget u‖ ‖increments u‖ := rfl

theorem norm_ev_le (u : Space β X B) (x : X) : ‖ev x u‖ ≤ ‖u‖ :=
  ((forget u).norm_coe_le_norm x).trans (norm_fst_le u.val)

theorem norm_quotient_le (u : Space β X B) (z : X × X) :
    ‖quotient β (forget u) z‖ ≤ ‖u‖ := by
  rw [← increments_apply]
  exact ((increments u).norm_coe_le_norm z).trans (norm_snd_le u.val)

theorem norm_sub_le (u : Space β X B) (x y : X) :
    ‖ev x u - ev y u‖ ≤ dist x y ^ β * ‖u‖ := by
  by_cases h : x = y
  · subst y
    rw [sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg dist_nonneg _) (norm_nonneg _)
  have bound := norm_quotient_le u (x,y)
  rw [norm_quotient, div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) _), mul_comm] at bound
  exact bound

theorem continuous_ev (hb : 0 < β) : Continuous (ev : X → Space β X B →L[ℝ] B) := by
  apply (Metric.continuous_iff' (f := (ev : X → Space β X B →L[ℝ] B))).mpr
  intro x ε he
  have lim : Tendsto (fun y => dist y x ^ β) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hb.ne'] using
      ((continuous_id.dist (continuous_const (y := x)) : Continuous (fun y => dist y x)).rpow_const
        (p := β) (fun _ => .inr hb.le)).tendsto x
  filter_upwards [lim.eventually (gt_mem_nhds he)] with y hy
  rw [dist_eq_norm (ev y : Space β X B →L[ℝ] B) (ev x)]
  exact lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound
    (ev y - ev x : Space β X B →L[ℝ] B) (Real.rpow_nonneg (dist_nonneg (x := y) (y := x)) β)
    (fun u => norm_sub_le u y x)) hy

variable {A : Type*} [TopologicalSpace A]

theorem continuous_iff {u : A → Space β X B} :
    Continuous u ↔ Continuous (fun p : A × X => ev p.2 (u p.1)) ∧
      Continuous (fun p : A × X × X => quotient β (forget (u p.1)) p.2) := by
  have eq : (fun p : A × X × X => quotient β (forget (u p.1)) p.2) =
      (fun p => increments (u p.1) p.2) := funext fun p => (increments_apply _ _).symm
  rw [eq]
  constructor
  · intro h
    exact ⟨(forget.continuous.comp (h.comp continuous_fst)).eval continuous_snd,
      (increments.continuous.comp (h.comp continuous_fst)).eval continuous_snd⟩
  · rintro ⟨h, q⟩
    have h' : Continuous (fun a => forget (u a)) :=
      (ContinuousMap.curry ⟨_,h⟩).continuous
    have q' : Continuous (fun a => increments (u a)) :=
      (ContinuousMap.curry ⟨_,q⟩).continuous
    exact (h'.prodMk q').subtype_mk (fun a => (u a).property)

end Kahler.Little
