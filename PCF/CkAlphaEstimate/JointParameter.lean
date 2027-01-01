module

public import PCF.CkAlphaEstimate.SpatialParameter
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Joint regularity in initial value, time and spatial displacement

The initial value varies on a fixed closed time interval. Continuity is
required only along the reference trajectory. At positive times a single
inverse function argument treats all three parameters simultaneously.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Operator.Pullback
open Function Set Filter Kahler.Parabolic Kahler.Parabolic.TimePath Kahler.Superposition
open scoped ContDiff Topology

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Operator E F} (p : G.Pullback W) {T t : ℝ} {x : E} {u : E → ℝ → E}

omit [NormedSpace ℝ E] in
/-- Continuity at each point of the base slice suffices for continuity
into the space of paths. Away from the given neighborhood the slices
need not even be paths. -/
private theorem path_family {A : Type*} [TopologicalSpace A] {a : A}
    {f : A → Icc (0:ℝ) t → E} (slices : ∀ᶠ b in 𝓝 a, Continuous (f b))
    (joint : ∀ r, ContinuousAt (uncurry f) (a,r)) :
    ∃ w : A → TimePath t E, ContinuousAt w a ∧ ∀ᶠ b in 𝓝 a, ∀ r, w b r = f b r := by
  let w := fun b => ContinuousMap.mkD (f b) 0
  have eq : ∀ᶠ b in 𝓝 a, ∀ r, w b r = f b r :=
    slices.mono fun _ h _ => ContinuousMap.mkD_apply_of_continuous h
  refine ⟨w,?_,eq⟩
  rw [ContinuousAt,ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro r
  rw [← nhds_prod_eq]
  have c : ContinuousAt (fun z => w z.1 z.2) (a,r) :=
    (joint r).congr_of_eventuallyEq
      (continuousAt_fst.eventually eq |>.mono fun z hz => hz z.2)
  have d : ContinuousAt (fun z : A × Icc (0:ℝ) t => w a z.2) (a,r) :=
    ((w a).continuous.comp continuous_snd).continuousAt
  exact (d.tendsto.prodMk_nhds c.tendsto).mono_right (nhds_le_uniformity _)

section
variable (sol : ∀ᶠ y in 𝓝 x, G.Solution (u y) (Icc 0 T) ∧ u y 0 = y)
  (ct : ∀ r ∈ Icc 0 T, ContinuousWithinAt (fun z : E × ℝ => u z.1 z.2)
    (univ ×ˢ Icc (0:ℝ) T) (x,r)) (ht : t ∈ Ioo 0 T)
include sol ct ht

private theorem joint_paths :
    ∃ w : E × ℝ × W → TimePath t E, ContinuousAt w 0 ∧
      ∀ᶠ a in 𝓝 0, G.Solution (u (x + a.1)) (Ico 0 T) ∧ u (x + a.1) 0 = x + a.1 ∧
        MapsTo (fun r => (1 + a.2.1) * r) (Icc 0 t) (Ico 0 T) ∧
        ∀ r : Icc (0:ℝ) t, w a r = p.act (r.val • a.2.2) (u (x + a.1) ((1 + a.2.1) * r.val)) := by
  have init : Tendsto (fun a : E × ℝ × W => x + a.1) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add continuous_fst :
      Continuous (fun a : E × ℝ × W => x + a.1)).tendsto 0
  have times : ∀ᶠ a : E × ℝ × W in 𝓝 0,
      MapsTo (fun r => (1 + a.2.1) * r) (Icc 0 t) (Ico 0 T) := by
    have low : ∀ᶠ a : E × ℝ × W in 𝓝 0, 0 < 1 + a.2.1 :=
      (continuous_const.add continuous_snd.fst).continuousAt.eventually (lt_mem_nhds (by simp))
    have high : ∀ᶠ a : E × ℝ × W in 𝓝 0, (1 + a.2.1) * t < T :=
      ((continuous_const.add continuous_snd.fst).mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using ht.2))
    filter_upwards [low,high] with a ha hb r hr
    exact ⟨mul_nonneg ha.le hr.1,(mul_le_mul_of_nonneg_left hr.2 ha.le).trans_lt hb⟩
  let f := fun (a : E × ℝ × W) (r : Icc (0:ℝ) t) =>
    p.act (r.val • a.2.2) (u (x + a.1) ((1 + a.2.1) * r.val))
  have slices : ∀ᶠ a in 𝓝 0, Continuous (f a) := by
    filter_upwards [init.eventually sol,times] with a hs h
    have c := hs.1.cont.comp_continuous (continuous_const.mul continuous_subtypeVal)
      (fun r : Icc (0:ℝ) t => Ico_subset_Icc_self (h r.2))
    exact p.strongCont.comp ((continuous_subtypeVal.smul continuous_const).prodMk c)
  have joint (r : Icc (0:ℝ) t) : ContinuousAt (uncurry f) (0,r) := by
    let d := fun z : (E × ℝ × W) × Icc (0:ℝ) t =>
      (x + z.1.1,(1 + z.1.2.1) * z.2.val)
    have cd : Continuous d := (continuous_const.add continuous_fst.fst).prodMk
      ((continuous_const.add continuous_fst.snd.fst).mul (continuous_subtypeVal.comp continuous_snd))
    have near : Tendsto d (𝓝 (0,r)) (𝓝[univ ×ˢ Icc (0:ℝ) T] (x,r.val)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa [d] using cd.tendsto (0,r)
      · filter_upwards [continuousAt_fst.eventually times] with z hz
        exact ⟨mem_univ _,Ico_subset_Icc_self (hz z.2.2)⟩
    have cu := (ct r (Icc_subset_Icc_right ht.2.le r.2)).tendsto.comp near
    have eq : d (0,r) = (x,r.val) := by simp [d]
    have c : ContinuousAt ((uncurry u) ∘ d) (0,r) := by
      rw [ContinuousAt,comp_apply,eq]
      exact cu
    exact p.strongCont.continuousAt.comp
      (((continuous_subtypeVal.comp continuous_snd).smul continuous_fst.snd.snd).continuousAt.prodMk_nhds c)
  obtain ⟨w,c,e⟩ := path_family slices joint
  refine ⟨w,c,?_⟩
  filter_upwards [init.eventually sol,times,e] with a hs h ev
  exact ⟨hs.1.restrict Ico_subset_Icc_self,hs.2,h,ev⟩

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]

/-- The transformed trajectory is smooth in the initial displacement,
time dilation and spatial velocity as a map into the strong path space. -/
theorem joint_transformed (th : G.Theory) :
    ∃ w : E × ℝ × W → TimePath t E, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ r : Icc (0:ℝ) t,
        w a r = p.act (r.val • a.2.2) (u (x + a.1) ((1 + a.2.1) * r.val)) := by
  obtain ⟨w,c,e⟩ := p.joint_paths sol ct ht
  let init := sol.self_of_nhds.1.restrict (Icc_subset_Icc_right ht.2.le)
  have base : w 0 = pack init.cont := by
    apply ContinuousMap.ext
    intro r
    rw [e.self_of_nhds.2.2.2]
    simp only [Prod.snd_zero,Prod.fst_zero,smul_zero,p.zero,add_zero,one_mul]
    rfl
  have adm (r : Icc (0:ℝ) t) : w 0 r ∈ G.U := by rw [base]; exact init.adm r.2
  have inside (r : Icc (0:ℝ) t) : ((0 : ℝ × W),r.val,w 0 r) ∈ p.domainPath :=
    p.origin _ (adm r)
  let V := fun q : (E × ℝ × W) × TimePath t E => timeSubst t p.rhs (q.1.2,q.2)
  have smooth : ContDiffAt ℝ ∞ V (0,w 0) :=
    (timeSubst_smooth _ p.open_path p.smooth_rhs inside).comp ((0 : E × ℝ × W),w 0)
      (f := fun q => (q.1.2,q.2)) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  refine ⟨w,?_,e.mono fun _ h => h.2.2.2⟩
  refine th.parameter_path_with_initial ht.1 init V w base c smooth ?_
    (fun a => x + a.1) (contDiffAt_const.add contDiffAt_fst) ?_ ?_
  · filter_upwards [within th.op (w 0) adm] with v hv
    apply ContinuousMap.ext
    intro r
    change timeSubst t p.rhs (0,v) r = _
    rw [timeSubst_apply p.smooth_rhs (fun r => p.origin r.val (hv r)),
      subst_apply th.smooth.continuousOn hv,p.rhs_zero _ (hv r)]
  · filter_upwards [e] with a ha
    rw [at_mem _ (left_mem_Icc.mpr ht.1.le),ha.2.2.2]
    simp only [zero_smul,p.zero,mul_zero,ha.2.1]
  · have near : Tendsto (fun a => (a.2,w a)) (𝓝 0) (𝓝 (0,w 0)) :=
      continuousAt_snd.prodMk_nhds c
    filter_upwards [e,near.eventually (timeSubst_near p.open_path inside)] with a ha hi
    exact p.moving ha.1 ha.2.2.1 ha.2.2.2 hi

end

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]

/-- Joint smoothing at every positive interior time. No derivative of
the pullback action on the initial trace is required. -/
theorem joint_interior (th : G.Theory)
    (sol : ∀ᶠ y in 𝓝 x, G.Solution (u y) (Icc 0 T) ∧ u y 0 = y)
    (ct : ∀ r ∈ Icc 0 T, ContinuousWithinAt (fun z : E × ℝ => u z.1 z.2)
      (univ ×ˢ Icc (0:ℝ) T) (x,r)) (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (fun z : E × ℝ × W => p.act z.2.2 (u z.1 z.2.1)) (x,t,0) := by
  obtain ⟨w,reg,e⟩ := p.joint_transformed sol ct ht th
  let q := fun z : E × ℝ × W => (z.1 - x,z.2.1 / t - 1,t⁻¹ • z.2.2)
  have dq : ContDiffAt ℝ ∞ q (x,t,0) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk
      (((contDiffAt_snd.fst.div_const t).sub contDiffAt_const).prodMk
        (contDiffAt_const.smul contDiffAt_snd.snd))
  have eq : q (x,t,0) = 0 := by simp [q,div_self ht.1.ne']
  let r : Icc (0:ℝ) t := ⟨t,right_mem_Icc.mpr ht.1.le⟩
  let ev : TimePath t E →L[ℝ] E := ContinuousMap.evalCLM ℝ r
  have atq : ContDiffAt ℝ ∞ w (q (x,t,0)) := by rwa [eq]
  refine (ev.contDiff.contDiffAt.comp _ (atq.comp _ dq)).congr_of_eventuallyEq ?_
  have near := dq.continuousAt.tendsto
  rw [eq] at near
  filter_upwards [near.eventually e] with z hz
  change _ = w (q z) r
  rw [hz]
  simp only [q,r,smul_inv_smul₀ ht.1.ne',add_sub_cancel,div_mul_cancel₀ _ ht.1.ne']

end PCF.ParabolicTheory.Operator.Pullback
