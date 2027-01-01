module

public import Kahler.Parabolic.FrozenCauchy
public import Kahler.Parabolic.FrozenEstimate
public import Kahler.Parabolic.FrozenDuhamel

/-! # Causality and homogeneous solutions of an autonomous equation

The bounded inverse on the whole unit interval gives a bound on every
past interval with exactly the same constant. The strong homogeneous
solution operators are jointly continuous in time and initial value.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set TimePath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T t : ℝ} {a : E} {f : ℝ → F} {u : ℝ → E}

/-- Extend the forcing by its last value. In particular the extension
uses no information about the given solution after time `t`. -/
theorem ZeroUnique.extend_past (rigid : ZeroUnique ι D)
    (hp : WellPosed ι (fun _ => D) 0 1)
    (sol : Solves ι D T a f u) (ht : t ∈ Icc 0 T) (le : t ≤ 1) :
    ∃ v, Solves ι D 1 a (fun s => f (min s t)) v ∧ EqOn u v (Icc 0 t) := by
  have cf := sol.data.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨v,hv⟩ := hp.autonomous a
    (cf.comp (continuous_id.min continuous_const).continuousOn (mapsTo_min_time ht.1))
  exact ⟨v,hv,rigid.eq ht.1 (sol.restrict ht.2) (hv.restrict_min ht.1 le)⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem WellPosed.homogeneous (hp : WellPosed ι (fun _ => D) 0 1) :
    ∃ R : ℝ → E → E, ContinuousOn (fun p : ℝ × E => R p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      ∀ a, Solves ι D 1 a 0 (fun t => R t a) := by
  obtain ⟨S,sol⟩ := hp.solution_operator continuousOn_const zero_lt_one
  refine ⟨fun t a => read (S (0,a)) t, ?_, fun a => ?_⟩
  · let I : Set (ℝ × E) := Icc (0:ℝ) 1 ×ˢ univ
    let time : I → Icc (0:ℝ) 1 := fun p => ⟨p.val.1,p.property.1⟩
    have ct : Continuous time := continuous_subtypeVal.fst.subtype_mk _
    have cs : Continuous (fun p : I => S (0,p.val.2)) :=
      S.continuous.comp (continuous_const.prodMk continuous_subtypeVal.snd)
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((cs.eval ct).congr fun p => (at_mem _ (time p).2).symm)
  · obtain ⟨h₀,h⟩ := sol (0,a)
    refine ⟨h.cont,h₀,continuousOn_const,fun t ht => ?_⟩
    simpa only [at_mem _ ht, zero_apply, Pi.zero_apply] using h.deriv t ht

/-- The same constant works for continuous weak forcing in the sup norm
and continuous strong forcing in the time integral norm. -/
theorem LocalRange.heat (exists_zero : LocalRange ι D) (rigid : ZeroUnique ι D) :
    ∃ C, Heat ι D 1 C := by
  have hp := exists_zero.wellPosed rigid zero_le_one
  obtain ⟨C,cp,est⟩ := hp.frozen_estimate
  refine ⟨C,cp,fun _ ht _ a _ hf => (exists_zero.wellPosed rigid ht.le).autonomous a hf,?_,?_⟩
  · intro T _ le a f u sol t ht B hb
    have endpt : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans le⟩
    obtain ⟨v,hv,eq⟩ := rigid.extend_past hp sol ht endpt.2
    rw [eq (right_mem_Icc.mpr ht.1)]
    exact est a _ v hv B (fun _ hx => hb _ (mapsTo_min_time ht.1 hx)) t endpt
  obtain ⟨R,cont,sol⟩ := hp.homogeneous
  have b (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (a : E) : ‖R t a‖ ≤ C * ‖a‖ := by
    simpa only [add_zero] using est a 0 _ (sol a) 0 (by simp) t ht
  intro T pos le q hq u hu t ht
  obtain ⟨v,hv,ineq⟩ := duhamel_of_homogeneous cont sol b (fun s => q (min s T))
    (hq.comp (continuous_id.min continuous_const).continuousOn (mapsTo_min_time pos.le))
  have same := rigid.eq pos.le hu (hv.restrict_min (f := ι ∘ q) pos.le le)
  have eq : EqOn (fun s => ‖q (min s T)‖) (fun s => ‖q s‖) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [min_eq_left (hs.2.trans ht.2)]
  rw [same ht, ← intervalIntegral.integral_congr eq]
  exact ineq t ⟨ht.1,ht.2.trans le⟩

end Kahler.Parabolic
