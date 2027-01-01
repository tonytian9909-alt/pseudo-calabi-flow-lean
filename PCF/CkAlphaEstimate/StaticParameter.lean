module

public import PCF.CkAlphaEstimate.SpatialParameter

/-! # Fixed spatial displacements up to the initial time

When the initial orbit is smooth, the displacement can be held constant
on the whole closed interval. There is no transport term. Smoothness of
the transformed velocity then follows by substitution in the same path
space, without differentiating the weak action in operator norm.
-/

@[expose] public section
namespace PCF.ParabolicTheory.Operator.Pullback
open Set Filter Kahler.Parabolic Kahler.Parabolic.TimePath Kahler.Superposition
open scoped ContDiff Topology

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {G : Operator E F} (p : G.Pullback W) {T : ℝ} {u : ℝ → E}
  (th : G.Theory) (sol : G.Solution u (Icc 0 T)) (ht : 0 < T)
  (init : ContDiffAt ℝ ∞ (fun b => p.act b (u 0)) 0)

include th sol ht init

private theorem static_paths :
    (∃ w : W → TimePath T E, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ b in 𝓝 0, ∀ r : Icc (0:ℝ) T, w b r = p.act b (u r)) ∧
    (∃ v : W → TimePath T F, ContDiffAt ℝ ∞ v 0 ∧
      ∀ᶠ b in 𝓝 0, ∀ r : Icc (0:ℝ) T, v b r = p.weak b (G.velocity (u r))) := by
  let path : C(W × Icc (0:ℝ) T,E) :=
    ⟨fun z => p.act z.1 (u z.2),
      p.strongCont.comp (continuous_fst.prodMk ((pack sol.cont).continuous.comp continuous_snd))⟩
  let w : W → TimePath T E := path.curry
  have ct : ContinuousAt w 0 := path.curry.continuous.continuousAt
  have base : w 0 = pack sol.cont := ContinuousMap.ext fun r => p.zero (u r)
  let proj := fun z : W × ℝ × E => (z.1,z.2.2)
  let U := proj ⁻¹' p.Ω
  have op : IsOpen U := p.op.preimage (continuous_fst.prodMk continuous_snd.snd)
  have smooth : ContDiffOn ℝ ∞ (p.field ∘ proj) U :=
    p.smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ hz => hz)
  have inside (r : Icc (0:ℝ) T) : ((0 : W),r.val,w 0 r) ∈ U := by
    rw [base]
    exact p.domain _ (sol.adm r.2)
  let V := timeSubst T (p.field ∘ proj)
  have reg : ContDiffAt ℝ ∞ V (0,w 0) := timeSubst_smooth U op smooth inside
  have near : ∀ᶠ b in 𝓝 (0 : W), ∀ r : Icc (0:ℝ) T, (b,r.val,w b r) ∈ U :=
    (continuousAt_id.prodMk_nhds ct).eventually (timeSubst_near op inside)
  have vel : ∀ᶠ b in 𝓝 (0 : W), ∀ r : Icc (0:ℝ) T,
      V (b,w b) r = p.weak b (G.velocity (u r)) := by
    filter_upwards [near] with b hb
    intro r
    exact (timeSubst_apply smooth hb r).trans (p.transform b _ (sol.adm r.2) (hb r))
  have dw : ContDiffAt ℝ ∞ w 0 := by
    refine th.parameter_path_with_initial ht sol V w base ct reg ?_ _ init ?_ ?_
    · have adm (r : Icc (0:ℝ) T) : w 0 r ∈ G.U := by rw [base]; exact sol.adm r.2
      filter_upwards [within th.op (w 0) adm] with z hz
      have into (r : Icc (0:ℝ) T) : ((0 : W),r.val,z r) ∈ U := p.domain _ (hz r)
      exact ContinuousMap.ext fun r => (timeSubst_apply smooth into r).trans
        ((p.identity _ (hz r)).trans (subst_apply th.smooth.continuousOn hz r).symm)
    · exact Eventually.of_forall fun b => at_mem (w b) (left_mem_Icc.mpr ht.le)
    · filter_upwards [vel] with b hb
      intro r hr
      rw [at_mem _ hr, hb]
      apply ((p.weak b).hasFDerivAt.comp_hasDerivWithinAt r (sol.deriv r hr)).congr_of_mem _ hr
      intro s hs
      rw [at_mem _ hs]
      exact p.compat b (u s)
  exact ⟨⟨w,dw,Eventually.of_forall fun _ _ => rfl⟩,
    ⟨fun b => V (b,w b),reg.comp 0 (f := fun b => (b,w b)) (contDiffAt_id.prodMk dw),vel⟩⟩

/-- Smooth parameter dependence in the strong path space, including time zero. -/
theorem static_path :
    ∃ w : W → TimePath T E, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ b in 𝓝 0, ∀ r : Icc (0:ℝ) T, w b r = p.act b (u r) :=
  (p.static_paths th sol ht init).1

/-- The transformed velocity is smooth in the weak path space on the same interval. -/
theorem static_velocity :
    ∃ v : W → TimePath T F, ContDiffAt ℝ ∞ v 0 ∧
      ∀ᶠ b in 𝓝 0, ∀ r : Icc (0:ℝ) T, v b r = p.weak b (G.velocity (u r)) :=
  (p.static_paths th sol ht init).2

end PCF.ParabolicTheory.Operator.Pullback
