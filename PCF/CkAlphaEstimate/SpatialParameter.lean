module

public import PCF.CkAlphaEstimate.ParameterPath
public import Kahler.TimeSubstitution
public import Kahler.MovingLinear
import Mathlib.Tactic.Linarith

/-! # Local changes of spatial coordinates in a parabolic equation

Use a spatial displacement `r • a` at time `r`, so that no pullback of the
initial data has to be differentiated. The operators acting on functions
are strongly continuous. Only the conjugated coefficients and transport
term are required to be smooth in the original spatial Banach spaces.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Operator
open Function Set Filter Kahler.Parabolic Kahler.Parabolic.TimePath Kahler.Superposition
open scoped ContDiff Topology

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Operator E F} {t T : ℝ} {u : ℝ → E}

/-- Static pullbacks. The displacement can be cut off outside a small
parameter ball. The transformed operator is defined on an open set of
pairs, since an arbitrary pullback need not preserve admissibility. -/
structure Pullback (G : Operator E F) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  act : W → E → E
  weak : W → F →L[ℝ] F
  zero : ∀ u, act 0 u = u
  strongCont : Continuous (fun z : W × E => act z.1 z.2)
  weakCont : Continuous (fun z : W × F => weak z.1 z.2)
  compat : ∀ a u, G.ι (act a u) = weak a (G.ι u)
  Ω : Set (W × E)
  op : IsOpen Ω
  domain : ∀ u ∈ G.U, (0, u) ∈ Ω
  field : W × E → F
  drift : W × E → W →L[ℝ] F
  smooth : ContDiffOn ℝ ∞ field Ω
  first : ContDiffOn ℝ ∞ drift Ω
  identity : ∀ u ∈ G.U, field (0,u) = G.velocity u
  transform : ∀ a u, u ∈ G.U → (a, act a u) ∈ Ω →
    field (a, act a u) = weak a (G.velocity u)
  deriv : ∀ a u, u ∈ G.U → (a, act a u) ∈ Ω →
    HasFDerivAt (fun b => weak b (G.ι u)) (drift (a, act a u)) a

namespace Pullback
variable (p : G.Pullback W)

def domainPath : Set ((ℝ × W) × ℝ × E) :=
  {x | (x.2.1 • x.1.2, x.2.2) ∈ p.Ω}

def rhs (x : (ℝ × W) × ℝ × E) : F :=
  p.drift (x.2.1 • x.1.2, x.2.2) x.1.2 + (1 + x.1.1) • p.field (x.2.1 • x.1.2, x.2.2)

theorem open_path : IsOpen p.domainPath :=
  p.op.preimage ((continuous_snd.fst.smul continuous_fst.snd).prodMk continuous_snd.snd)

theorem smooth_rhs : ContDiffOn ℝ ∞ p.rhs p.domainPath := by
  have h : ContDiffOn ℝ ∞ (fun x : (ℝ × W) × ℝ × E => (x.2.1 • x.1.2, x.2.2)) p.domainPath :=
    (contDiffOn_snd.fst.smul contDiffOn_fst.snd).prodMk contDiffOn_snd.snd
  exact ((p.first.comp h (fun _ hx => hx)).clm_apply contDiffOn_fst.snd).add
    ((contDiffOn_const.add contDiffOn_fst.fst).smul (p.smooth.comp h (fun _ hx => hx)))

theorem origin (r : ℝ) {x : E} (hx : x ∈ G.U) : ((0 : ℝ × W),r,x) ∈ p.domainPath := by
  simpa only [domainPath, mem_ofPred_eq, Prod.snd_zero, smul_zero] using p.domain x hx

theorem rhs_zero (r : ℝ) {x : E} (hx : x ∈ G.U) :
    p.rhs (0,r,x) = G.velocity x := by
  simp [rhs, p.identity x hx]

/-- A time dilation and a linearly growing displacement. The formula
is valid at both endpoints, with derivatives relative to the interval. -/
theorem moving (sol : G.Solution u (Ico 0 T)) {a : ℝ × W}
    (times : MapsTo (fun r => (1 + a.1) * r) (Icc 0 t) (Ico 0 T))
    {v : TimePath t E}
    (ev : ∀ r : Icc (0:ℝ) t, v r = p.act (r.val • a.2) (u ((1 + a.1) * r.val)))
    (inside : ∀ r : Icc (0:ℝ) t, (a,r.val,v r) ∈ p.domainPath) (r : ℝ) (hr : r ∈ Icc 0 t) :
    HasDerivWithinAt (fun s => G.ι (read v s)) (read (timeSubst t p.rhs (a,v)) r) (Icc 0 t) r := by
  have ht := sol.adm (times hr)
  have hp := inside ⟨r,hr⟩
  rw [ev] at hp
  have d := (sol.deriv _ (times hr)).scomp r
    (((hasDerivAt_id' r).const_mul (1 + a.1)).hasDerivWithinAt) times
  rw [mul_one] at d
  have path : HasDerivAt (fun s : ℝ => s • a.2) a.2 r := by
    simpa only [one_smul] using! (hasDerivAt_id' r).smul_const a.2
  have e := (p.deriv (r • a.2) _ ht hp).comp_hasDerivAt r path
  have moving := Kahler.hasDerivWithinAt_moving (B := p.weak) (a := a.2)
    p.weakCont.continuousAt d e
  rw [at_mem _ hr, timeSubst_apply p.smooth_rhs inside, ev, rhs]
  dsimp only
  rw [p.transform _ _ ht hp, ← map_smul]
  exact moving.congr_of_mem (fun x hx => by rw [at_mem _ hx, ev, p.compat]; rfl) hr

/-- The time clamp is used only to define a continuous family on the
whole parameter space. The formula near zero uses the original path. -/
theorem paths (sol : G.Solution u (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    ∃ w : ℝ × W → TimePath t E, Continuous w ∧
      ∀ᶠ a in 𝓝 0, MapsTo (fun r => (1 + a.1) * r) (Icc 0 t) (Ico 0 T) ∧
        ∀ r : Icc (0:ℝ) t, w a r = p.act (r.val • a.2) (u ((1 + a.1) * r.val)) := by
  obtain ⟨L,lt,lt'⟩ := exists_between ht.2
  let f := fun r : ℝ => max 0 (min L r)
  have cf : Continuous (u ∘ f) :=
    sol.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun r => ⟨le_max_left _ _, max_lt (ht.1.trans ht.2) ((min_le_left _ _).trans_lt lt')⟩)
  let path : C((ℝ × W) × Icc (0:ℝ) t,E) :=
    ⟨fun z => p.act (z.2.val • z.1.2) ((u ∘ f) ((1 + z.1.1) * z.2.val)),
      p.strongCont.comp (((continuous_subtypeVal.comp continuous_snd).smul
        continuous_fst.snd).prodMk (cf.comp ((continuous_const.add continuous_fst.fst).mul
          (continuous_subtypeVal.comp continuous_snd))))⟩
  refine ⟨path.curry,path.curry.continuous,?_⟩
  have low : ∀ᶠ a : ℝ × W in 𝓝 0, 0 < 1 + a.1 :=
    (continuous_const.add continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp))
  have high : ∀ᶠ a : ℝ × W in 𝓝 0, (1 + a.1) * t < L :=
    ((continuous_const.add continuous_fst).mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using lt))
  filter_upwards [low,high] with a ha hb
  have bound (r) (hr : r ∈ Icc (0:ℝ) t) : (1 + a.1) * r ∈ Icc (0:ℝ) L :=
    ⟨mul_nonneg ha.le hr.1, (mul_le_mul_of_nonneg_left hr.2 ha.le).trans hb.le⟩
  refine ⟨fun r hr => Icc_subset_Ico_right lt' (bound r hr), fun r => ?_⟩
  change p.act _ (u (max 0 (min L _))) = _
  rw [min_eq_right (bound _ r.2).2, max_eq_right (bound _ r.2).1]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]

theorem transformed (th : G.Theory) (sol : G.Solution u (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    ∃ w : ℝ × W → TimePath t E, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ r : Icc (0:ℝ) t,
        w a r = p.act (r.val • a.2) (u ((1 + a.1) * r.val)) := by
  obtain ⟨w,ct,h⟩ := p.paths sol ht
  let init := sol.restrict (Icc_subset_Ico_right ht.2)
  have base : w 0 = pack init.cont := by
    apply ContinuousMap.ext
    intro r
    rw [h.self_of_nhds.2]
    simp only [Prod.snd_zero, Prod.fst_zero, smul_zero, p.zero, add_zero, one_mul]
    rfl
  have adm (r : Icc (0:ℝ) t) : w 0 r ∈ G.U := by rw [base]; exact init.adm r.2
  have inside (r : Icc (0:ℝ) t) : ((0 : ℝ × W),r.val,w 0 r) ∈ p.domainPath :=
    p.origin _ (adm r)
  refine ⟨w, ?_, h.mono (fun _ ha => ha.2)⟩
  apply th.parameter_path ht.1 init (timeSubst t p.rhs) w base ct.continuousAt
    (timeSubst_smooth _ p.open_path p.smooth_rhs inside)
  · filter_upwards [within th.op (w 0) adm] with v hv
    apply ContinuousMap.ext
    intro r
    rw [timeSubst_apply p.smooth_rhs (fun r => p.origin r.val (hv r)),
      subst_apply th.smooth.continuousOn hv, p.rhs_zero _ (hv r)]
  · filter_upwards [h] with a ha
    rw [at_mem _ (left_mem_Icc.mpr ht.1.le), ha.2]
    simp only [zero_smul, p.zero, mul_zero]
  · have near : Tendsto (fun a => (a, w a)) (𝓝 0) (𝓝 (0, w 0)) :=
      (continuous_id.prodMk ct).continuousAt
    filter_upwards [h,near.eventually (timeSubst_near p.open_path inside)] with a ha hi
    exact p.moving sol ha.1 ha.2 hi

/-- Read the endpoint at all nearby times and all nearby displacements.
Neither direction claims differentiability at the initial time. -/
theorem interior (th : G.Theory) (sol : G.Solution u (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (fun z : ℝ × W => p.act z.2 (u z.1)) (t,0) := by
  obtain ⟨w,reg,e⟩ := p.transformed th sol ht
  let q := fun z : ℝ × W => (z.1 / t - 1, t⁻¹ • z.2)
  have dq : ContDiffAt ℝ ∞ q (t,0) :=
    ((contDiffAt_fst.div_const t).sub contDiffAt_const).prodMk
      (contDiffAt_const.smul contDiffAt_snd)
  have eq : q (t,0) = 0 := by simp [q,div_self ht.1.ne']
  let r : Icc (0:ℝ) t := ⟨t,right_mem_Icc.mpr ht.1.le⟩
  let ev : TimePath t E →L[ℝ] E := ContinuousMap.evalCLM ℝ r
  have atq : ContDiffAt ℝ ∞ w (q (t,0)) := by rwa [eq]
  refine (ev.contDiff.contDiffAt.comp _ (atq.comp _ dq)).congr_of_eventuallyEq ?_
  have near := dq.continuousAt.tendsto
  rw [eq] at near
  filter_upwards [near.eventually e] with z hz
  change _ = w (q z) r
  rw [hz]
  simp only [q,r,smul_inv_smul₀ ht.1.ne',add_sub_cancel, div_mul_cancel₀ _ ht.1.ne']

end Pullback
end PCF.ParabolicTheory.Operator
