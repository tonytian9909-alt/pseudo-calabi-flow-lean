module

public import Kahler.Parabolic.ParabolicData
public import Kahler.Parabolic.FrozenEstimate
public import Kahler.Superposition
import Kahler.SurjectionPath

/-! # Method of continuity on a fixed parabolic graph

A graph element is a strong path with zero initial value and its weak
time derivative. Only the residual operator depends on the coefficient.
An estimate on the strong path controls both components of the graph,
with a constant allowed to depend on that coefficient.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Set Function TimePath ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ι : E →L[ℝ] F)

/-- The graph of (ιu)' = v with u(0) = 0. -/
def zeroGraph : Submodule ℝ (TimePath 1 E × TimePath 1 F) :=
  WellPosed.graph ι (T := 1) (W := fun _ => 0) continuousOn_const ⊓
    ((ContinuousMap.evalCLM ℝ (⟨0,left_mem_Icc.mpr zero_le_one⟩ : Icc (0:ℝ) 1)).comp
      (fst ℝ _ _)).ker

abbrev ZeroGraph := ↥(zeroGraph ι)

namespace ZeroGraph

theorem closed : IsClosed (zeroGraph ι : Set (TimePath 1 E × TimePath 1 F)) :=
  (WellPosed.closed_graph ι (T := 1) (W := fun _ => 0) continuousOn_const).inter
    (ContinuousLinearMap.isClosed_ker _)

instance [CompleteSpace E] [CompleteSpace F] : CompleteSpace (ZeroGraph ι) :=
  (closed ι).completeSpace_coe

theorem mem (u : TimePath 1 E) (v : TimePath 1 F) :
    (u,v) ∈ zeroGraph ι ↔ Solves ι 0 1 0 (read v) (read u) := by
  have h := WellPosed.mem_graph ι (W := fun _ => 0) continuousOn_const zero_lt_one u v
  have e := at_mem u (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  exact ⟨fun m => ⟨cont u,e.trans m.2,cont v,(h.mp m.1).deriv⟩,
    fun s => ⟨h.mpr ⟨s.cont,s.deriv⟩,e.symm.trans s.initial⟩⟩

/-- The only varying part of the residual is multiplication by D. -/
def op (D : E →L[ℝ] F) : ZeroGraph ι →L[ℝ] TimePath 1 F :=
  (snd ℝ _ _).comp (zeroGraph ι).subtypeL -
    (Superposition.applyFamily (ContinuousMap.const _ D)).comp
      ((fst ℝ _ _).comp (zeroGraph ι).subtypeL)

private theorem continuous_residual {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (state : G →L[ℝ] TimePath 1 E) (speed : G →L[ℝ] TimePath 1 F) :
    Continuous (fun D : E →L[ℝ] F =>
      speed - (Superposition.applyFamily (ContinuousMap.const _ D)).comp state) := by
  have lift : Continuous (fun D : E →L[ℝ] F =>
      Superposition.applyFamily (ContinuousMap.const ↥(Icc (0:ℝ) 1) D)) :=
    Superposition.applyFamily.continuous.comp (ContinuousLinearMap.const ℝ _).continuous
  exact (continuous_const (y := speed)).sub (lift.clm_comp (continuous_const (y := state)))

theorem continuous_op : Continuous (op ι) := by
  simpa only using! continuous_residual (E := E) (F := F) (G := ZeroGraph ι)
    ((fst ℝ _ _).comp (zeroGraph ι).subtypeL) ((snd ℝ _ _).comp (zeroGraph ι).subtypeL)

variable {ι} (D : E →L[ℝ] F)

theorem op_apply (w : ZeroGraph ι) (t : Icc (0:ℝ) 1) :
    op ι D w t = w.val.2 t - D (w.val.1 t) := rfl

theorem solves (w : ZeroGraph ι) :
    Solves ι D 1 0 (read (op ι D w)) (read w.val.1) := by
  have s := (mem ι _ _).mp w.property
  refine ⟨s.cont,s.initial,cont _,fun t ht => ?_⟩
  have q := s.deriv t ht
  simpa only [zero_apply, zero_add, at_mem _ ht, op_apply, add_sub_cancel] using q

theorem range_eq :
    range (op ι D) = {f : TimePath 1 F | ∃ u, Solves ι D 1 0 (read f) u} := by
  ext f
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,solves D w⟩
  · rintro ⟨u,s⟩
    let v := pack ((D.continuous.comp_continuousOn s.cont).add s.data)
    have sv : Solves ι 0 1 0 (read v) u := by
      refine ⟨s.cont,s.initial,cont _,fun t ht => ?_⟩
      rw [zero_apply, zero_add, at_mem _ ht]
      exact s.deriv t ht
    have m : (pack s.cont,v) ∈ zeroGraph ι :=
      (mem ι _ _).mpr (sv.congr zero_le_one (restrict_eq _) (fun _ _ => rfl))
    refine ⟨⟨_,m⟩,ContinuousMap.ext fun t => ?_⟩
    change D (u t) + read f t - D (u t) = f t
    rw [at_mem _ t.2,add_sub_cancel_left]

theorem lower_bound (h : Apriori ι D) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, c * ‖w‖ ≤ ‖op ι D w‖ := by
  obtain ⟨C,hc,est⟩ := h
  let K := max C (‖D‖ * C + 1)
  have hk : 0 < K := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg D) hc) zero_lt_one) (le_max_right _ _)
  refine ⟨K⁻¹, inv_pos.mpr hk, fun w => (inv_mul_le_iff₀ hk).mpr ?_⟩
  let f := op ι D w
  have bound (t : Icc (0:ℝ) 1) : ‖w.val.1 t‖ ≤ C * ‖f‖ := by
    have a := est _ _ (solves D w) ‖f‖ (by
      intro x hx
      rw [at_mem _ hx]
      exact f.norm_coe_le_norm _) t t.2
    rwa [at_mem _ t.2] at a
  have pos := mul_nonneg hk.le (norm_nonneg f)
  change ‖w.val‖ ≤ K * ‖f‖
  rw [Prod.norm_def]
  refine max_le ((ContinuousMap.norm_le _ pos).mpr fun t =>
    (bound t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
    ((ContinuousMap.norm_le _ pos).mpr fun t => ?_)
  calc
    ‖w.val.2 t‖ = ‖D (w.val.1 t) + f t‖ := by rw [show f = _ from rfl, op_apply, add_sub_cancel]
    _ ≤ ‖D (w.val.1 t)‖ + ‖f t‖ := norm_add_le _ _
    _ ≤ ‖D‖ * (C * ‖f‖) + ‖f‖ := add_le_add
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound t) (norm_nonneg D)))
      (f.norm_coe_le_norm t)
    _ = (‖D‖ * C + 1) * ‖f‖ := by rw [add_mul, one_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f)

end ZeroGraph

variable {ι} [CompleteSpace E] [CompleteSpace F]

-- Identify the graph's subtype topology with its norm topology.
set_option backward.isDefEq.respectTransparency false in
theorem localRange_of_dense {A : Type*} [TopologicalSpace A] {U : Set A}
    {L : A → E →L[ℝ] F} (conn : IsPreconnected U) (cont : ContinuousOn L U)
    (est : ∀ u ∈ U, Apriori ι (L u)) {u₀ : A} (base : u₀ ∈ U)
    (dense : DenseForcing ι (L u₀)) : ∀ u ∈ U, LocalRange ι (L u) := by
  have start : DenseRange (ZeroGraph.op ι (L u₀)) := by
    rw [denseRange_iff_closure_range, ZeroGraph.range_eq]
    exact Dense.closure_eq dense
  have all := bijective_on_of_lower_bound (E := ZeroGraph ι) (F := TimePath 1 F)
    (L := fun u => ZeroGraph.op ι (L u)) conn
    ((ZeroGraph.continuous_op ι).comp_continuousOn cont)
    (fun u hu => ZeroGraph.lower_bound (ι := ι) (L u) (est u hu)) base start
  intro u hu
  refine ⟨1,zero_lt_one,fun f hf => ?_⟩
  obtain ⟨w,hw⟩ := (all u hu).2 (pack hf)
  have s := ZeroGraph.solves (L u) w
  rw [hw] at s
  exact ⟨_,s.congr zero_le_one (fun _ _ => rfl) (restrict_eq hf).symm⟩

end Kahler.Parabolic
