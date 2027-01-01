module

public import PCF.CkAlphaEstimate.SpatialParameter

/-! # Strong time regularity by dilation

Use the joint time and space transformation with identity spatial
pullbacks. The parameter (a−1,0) produces the path r ↦ u(a r) on
the entire closed interval [0,t], with no strong time derivative
assumed on the original path.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator.Theory
open Set Filter Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F}
  {T t : ℝ} {u : ℝ → E}

private noncomputable def stationaryPullback (th : G.Theory) : G.Pullback ℝ where
  act _ := id
  weak _ := ContinuousLinearMap.id ℝ F
  zero _ := rfl
  strongCont := continuous_snd
  weakCont := continuous_snd
  compat _ _ := rfl
  Ω := univ ×ˢ G.U
  op := isOpen_univ.prod th.op
  domain _ h := ⟨mem_univ _, h⟩
  field := G.velocity ∘ Prod.snd
  drift _ := 0
  smooth := th.smooth.comp contDiffOn_snd (fun _ h => h.2)
  first := contDiffOn_const
  identity _ _ := rfl
  transform _ _ _ _ := rfl
  deriv a x _ _ := hasFDerivAt_const (G.ι x) a

variable [CompleteSpace E] [CompleteSpace F]

/-- A smooth branch in the strong path space through the original solution.
The parameter changes the speed but leaves the initial datum fixed. -/
theorem time_dilation (th : G.Theory) (s : G.Solution u (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    ∃ p : ℝ → TimePath t E, ContDiffAt ℝ ∞ p 1 ∧
      ∀ᶠ a in 𝓝 1, ∀ r ∈ Icc 0 t, read (p a) r = u (a * r) := by
  obtain ⟨w, dw, eq⟩ := th.stationaryPullback.transformed th s ht
  let shift := fun a : ℝ => (a - 1, (0 : ℝ))
  have ds : ContDiffAt ℝ ∞ shift 1 :=
    (contDiffAt_id.sub contDiffAt_const).prodMk contDiffAt_const
  have base : shift 1 = 0 := by simp [shift]
  have near := ds.continuousAt.tendsto
  rw [base] at near
  have reg : ContDiffAt ℝ ∞ w (shift 1) := by rwa [base]
  refine ⟨w ∘ shift, reg.comp _ ds, ?_⟩
  filter_upwards [near.eventually eq] with a ha
  intro r hr
  rw [Function.comp_apply, at_mem _ hr, ha]
  change u ((1 + (a - 1)) * r) = u (a * r)
  rw [add_sub_cancel]

/-- Interior regularity in the strong space E. The input time derivative
is required only after applying the weak realization G.ι. -/
theorem time_smooth (th : G.Theory) (s : G.Solution u (Ico 0 T)) :
    ContDiffOn ℝ ∞ u (Ioo 0 T) := by
  intro t ht
  obtain ⟨p,sp,eq⟩ := th.time_dilation s ht
  have dt : ContDiffAt ℝ ∞ (fun r => r / t) t := contDiffAt_id.div_const t
  have near : Tendsto (fun r => r / t) (𝓝 t) (𝓝 1) := by
    simpa only [div_self ht.1.ne'] using dt.continuousAt.tendsto
  have sp' : ContDiffAt ℝ ∞ p (t / t) := by rwa [div_self ht.1.ne']
  have cp := sp'.comp t (f := fun r => r / t) dt
  let e : TimePath t E →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨t,right_mem_Icc.mpr ht.1.le⟩
  apply ContDiffAt.contDiffWithinAt
  refine (e.contDiff.contDiffAt.comp t cp).congr_of_eventuallyEq ?_
  filter_upwards [near.eventually eq] with r hr
  have h := hr t (right_mem_Icc.mpr ht.1.le)
  rw [div_mul_cancel₀ _ ht.1.ne', at_mem _ (right_mem_Icc.mpr ht.1.le)] at h
  exact h.symm

end PCF.ParabolicTheory.Operator.Theory
