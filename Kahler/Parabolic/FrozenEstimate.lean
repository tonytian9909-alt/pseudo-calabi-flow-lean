module

public import Kahler.Heat.HeatCoordinates
public import Kahler.Parabolic.ParabolicPatching
import Kahler.ClosedDerivative
import Kahler.Superposition
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Operator.Banach

/-! # A uniform estimate from existence and uniqueness on one interval

Take the closed graph of the time derivative in the lower space. The
initial value and the forcing give Banach coordinates on the preimage
of this graph in the strong path space. The bounded inverse theorem
then supplies a single estimate for all data.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Set TimePath Function ContinuousLinearMap Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {W : ℝ → E →L[ℝ] F} {T : ℝ}

namespace WellPosed
section Graph
variable (ι : E →L[ℝ] F) (cw : ContinuousOn W (Icc 0 T))

private def observe : TimePath T E × TimePath T F →L[ℝ] TimePath T F :=
  (ι.compLeftContinuous ℝ _).comp (fst ℝ _ _)

private def velocity : TimePath T E × TimePath T F →L[ℝ] TimePath T (ℝ →L[ℝ] F) :=
  ((lsmul ℝ ℝ).flip.compLeftContinuous ℝ _).comp
    (((Superposition.applyFamily (pack cw)).comp (fst ℝ _ _)) + snd ℝ _ _)

/-- Closed graph of strong paths with their forcing. At zero coefficient
the second component is precisely the weak time derivative. -/
@[no_expose] def graph : Submodule ℝ (TimePath T E × TimePath T F) where
  carrier := {z | HasInteriorDeriv (Icc 0 T) (observe ι z) (velocity cw z)}
  zero_mem' := by
    simp only [mem_ofPred_eq, map_zero]
    exact .zero
  add_mem' := by
    intro u v hu hv
    simp only [mem_ofPred_eq, map_add]
    exact hu.add hv
  smul_mem' := by
    intro k u hu
    simp only [mem_ofPred_eq, map_smul]
    exact hu.smul k

theorem closed_graph :
    IsClosed (graph ι cw : Set (TimePath T E × TimePath T F)) :=
  (isClosed_hasInteriorDeriv _).preimage ((observe ι).continuous.prodMk (velocity cw).continuous)

theorem mem_graph (ht : 0 < T) (u : TimePath T E) (f : TimePath T F) :
    (u,f) ∈ graph ι cw ↔ Strong ι W (read f) (read u) (Icc 0 T) := by
  let g (t : ℝ) := ι (read u t)
  have obs (s : Icc (0:ℝ) T) : g s = observe ι (u,f) s := congrArg ι (at_mem u s.2)
  let d (t : ℝ) := toSpanSingleton ℝ (W t (read u t) + read f t)
  have vel (s : Icc (0:ℝ) T) : d s = velocity cw (u,f) s := by
    unfold d
    rw [at_mem _ s.2, at_mem _ s.2]
    rfl
  change HasInteriorDeriv _ _ _ ↔ _
  constructor
  · intro h
    have diff (t) (hx : t ∈ Ioo 0 T) : HasFDerivAt g (d t) t := by
      rw [vel ⟨t,Ioo_subset_Icc_self hx⟩]
      exact h.hasFDerivAt obs (by rwa [interior_Icc])
    have cg := ι.continuous.comp_continuousOn (cont u)
    have cd : ContinuousOn d (Icc 0 T) :=
      (lsmul ℝ ℝ).flip.continuous.comp_continuousOn ((cw.clm_apply (cont u)).add (cont f))
    refine ⟨cont u,fun t hx => ?_⟩
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo ht.ne]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (diff y hy).differentiableAt.differentiableWithinAt)
      (convex_Ioo _ _) isOpen_Ioo ?_ ?_
    · rw [closure_Ioo ht.ne]
      exact fun y hy => (cg y hy).mono Ioo_subset_Icc_self
    · apply ((cd t hx).mono Ioo_subset_Icc_self).tendsto.congr'
      exact eventually_mem_nhdsWithin.mono fun y hy => (diff y hy).fderiv.symm
  · intro h
    apply HasInteriorDeriv.of_hasFDerivAt obs
    intro t hx
    rw [← vel]
    rw [interior_Icc] at hx
    exact ((h.deriv _ (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasFDerivAt

end Graph

variable [CompleteSpace E] [CompleteSpace F]

/-- For continuous coefficients, well-posedness gives a bounded solution
operator on the whole interval, with no prior estimate. -/
theorem solution_operator (hp : WellPosed ι W 0 T) (cw : ContinuousOn W (Icc 0 T)) (ht : 0 < T) :
    ∃ R : (TimePath T F × E) →L[ℝ] TimePath T E, ∀ z,
      read (R z) 0 = z.2 ∧ Strong ι W (read z.1) (read (R z)) (Icc 0 T) := by
  let G := graph ι cw
  let : CompleteSpace G := (closed_graph ι cw).completeSpace_coe
  let t₀ : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr ht.le⟩
  let path : G →L[ℝ] TimePath T E := (fst ℝ _ _).comp G.subtypeL
  let data : G →L[ℝ] TimePath T F × E :=
    ((snd ℝ _ _).comp G.subtypeL).prod ((ContinuousMap.evalCLM ℝ t₀).comp path)
  have eq (p : G) : read (path p) 0 = (data p).2 := at_mem _ t₀.2
  have sol (p : G) : Strong ι W (read (data p).1) (read (path p)) (Icc 0 T) :=
    (mem_graph ι cw ht p.val.1 p.val.2).mp p.property
  have inj : Injective data := by
    intro p q h
    obtain ⟨_,_,_,uniq⟩ := hp (data q).2 _ (cont (data q).1)
    have sp := sol p
    rw [h] at sp
    have e := (uniq _ ((eq p).trans (congrArg Prod.snd h)) sp).symm.trans (uniq _ (eq q) (sol q))
    exact Subtype.ext (Prod.ext (TimePath.ext e) (congrArg Prod.fst h))
  have surj : Surjective data := by
    rintro ⟨f,a⟩
    obtain ⟨u,h₀,hu,_⟩ := hp a _ (cont f)
    have mem : (pack hu.cont,f) ∈ G :=
      (mem_graph ι cw ht _ _).mpr (hu.congr (restrict_eq hu.cont))
    exact ⟨⟨_,mem⟩,Prod.ext rfl h₀⟩
  let e := ContinuousLinearEquiv.ofBijective (σ := RingHom.id ℝ) (E := ↥G)
    (F := TimePath T F × E) data (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
  refine ⟨path.comp e.symm.toContinuousLinearMap, fun z => ?_⟩
  have h : data (e.symm z) = z := e.apply_symm_apply z
  have hz := sol (e.symm z)
  rw [h] at hz
  exact ⟨(eq _).trans (congrArg Prod.snd h), hz⟩

/-- One bound for all initial values and forcings, including the weak
velocity. The constant can depend on the entire coefficient path. -/
theorem estimate (c : WellPosed ι W 0 T) (cw : ContinuousOn W (Icc 0 T)) (ht : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ → E) (f : ℝ → F), ContinuousOn f (Icc 0 T) →
      Strong ι W f u (Icc 0 T) → ∀ b : ℝ, (∀ t ∈ Icc 0 T, ‖f t‖ ≤ b) →
      ∀ t ∈ Icc 0 T, ‖u t‖ + ‖W t (u t) + f t‖ ≤ K * (‖u 0‖ + b) := by
  obtain ⟨R,hr⟩ := c.solution_operator cw ht
  let V := (Superposition.applyFamily (pack cw)).comp R + fst ℝ _ _
  refine ⟨‖R‖ + ‖V‖, add_nonneg (norm_nonneg R) (norm_nonneg V), ?_⟩
  intro u f cf hu b hb t ts
  let z := (pack cf, u 0)
  obtain ⟨h₀,hs⟩ := hr z
  obtain ⟨_,_,_,uniq⟩ := c (u 0) f cf
  have h : Strong ι W f (read (R z)) (Icc 0 T) := by
    refine ⟨hs.cont, fun s hx => ?_⟩
    rw [restrict_eq cf hx]
    exact hs.deriv s hx
  have e : R z ⟨t,ts⟩ = u t :=
    (at_mem _ ts).symm.trans (((uniq _ h₀ h).symm.trans (uniq u rfl hu)) ts)
  have bp := (norm_nonneg _).trans (hb t ts)
  have bf : ‖pack cf‖ ≤ b := (ContinuousMap.norm_le _ bp).mpr fun i => hb _ i.2
  have m : ‖z‖ ≤ ‖u 0‖ + b := by
    rw [Prod.norm_def]
    exact max_le (bf.trans (le_add_of_nonneg_left (norm_nonneg _))) (le_add_of_nonneg_right bp)
  rw [← e, add_mul]
  exact add_le_add (((R z).norm_coe_le_norm _).trans
    ((R.le_opNorm z).trans (mul_le_mul_of_nonneg_left m (norm_nonneg R))))
    (((V z).norm_coe_le_norm ⟨t,ts⟩).trans
      ((V.le_opNorm z).trans (mul_le_mul_of_nonneg_left m (norm_nonneg V))))

theorem frozen_estimate (hp : WellPosed ι (fun _ => D) 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (f : ℝ → F) (u : ℝ → E), Solves ι D 1 a f u →
      ∀ B : ℝ, (∀ s ∈ Icc 0 1, ‖f s‖ ≤ B) → ∀ t ∈ Icc 0 1, ‖u t‖ ≤ C * (‖a‖ + B) := by
  obtain ⟨K,hk,bound⟩ := hp.estimate continuousOn_const zero_lt_one
  refine ⟨K + 1, add_pos_of_nonneg_of_pos hk zero_lt_one, ?_⟩
  intro a f u hu B hb t ht
  have h := bound u f hu.data ⟨hu.cont,hu.deriv⟩ B hb t ht
  rw [hu.initial] at h
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hb t ht)))))

end WellPosed
end Kahler.Parabolic
