module

public import PCF.CkAlphaEstimate.SpatialParameter

/-! # Spatial evaluation and the derivative at an interior time

A weak-space evaluation need not be differentiable as a function of
the observation point. A change of coordinates moves the observation
point into the solution, where we have parameter regularity.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Filter
open scoped Topology ContDiff

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Operator E F} {t T : ℝ} {u : ℝ → E}

/-- The same pullback realizes small translations for all states. -/
def Translates (G : Operator E F) (ev : W → F →L[ℝ] ℝ) (y : W) : Prop :=
  ∃ p : G.Pullback W, ∀ᶠ b in 𝓝 (0 : W), ∀ v,
    ev y (G.ι (p.act b v)) = ev (y+b) (G.ι v)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem Solution.observed_deriv (sol : G.Solution u (Icc 0 T)) (ht : t ∈ Ioo 0 T)
    (ev : W → F →L[ℝ] ℝ) :
    (fun y => _root_.deriv (fun s => ev y (G.ι (u s))) t) = fun y => ev y (G.velocity (u t)) := by
  funext y
  have h := (sol.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ((ev y).hasFDerivAt.comp_hasDerivAt t h).deriv

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]

theorem Translates.smooth_velocity {ev : W → F →L[ℝ] ℝ} {y : W}
    (tr : G.Translates ev y) (th : G.Theory) (sol : G.Solution u (Icc 0 T))
    (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (fun z => ev z (G.velocity (u t))) y := by
  obtain ⟨p,read⟩ := tr
  let f := fun z s => ev z (G.ι (u s))
  have sm : ContDiffAt ℝ ∞ (Function.uncurry f) (y,t) := by
    let q := fun z : W × ℝ => (z.2,z.1-y)
    have dq : ContDiffAt ℝ ∞ q (y,t) := contDiffAt_snd.prodMk (contDiffAt_fst.sub contDiffAt_const)
    have joint := p.interior th (sol.restrict Ico_subset_Icc_self) ht
    rw [show (t,0) = q (y,t) by simp [q]] at joint
    refine (((ev y).comp G.ι).contDiff.contDiffAt.comp (y,t)
      (joint.comp (y,t) dq)).congr_of_eventuallyEq ?_
    have near := dq.snd.continuousAt.tendsto
    change Tendsto (fun z : W × ℝ => z.1-y) (𝓝 (y,t)) (𝓝 (y-y)) at near
    rw [sub_self] at near
    filter_upwards [near.eventually read] with z hz
    simpa only [add_sub_cancel] using! (hz (u z.2)).symm
  rw [← sol.observed_deriv ht ev]
  have d := sm.fderiv (g := fun _ => t) (m := ∞) contDiffAt_const (by simp)
  exact d.clm_apply (contDiffAt_const (c := (1:ℝ)))

end PCF.ParabolicTheory.Operator
