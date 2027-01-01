module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth substitution on compactly parametrized continuous functions

The Fréchet derivative acts pointwise. Compactness supplies a common radius
for the first-order remainder on the entire image. No local compactness or
completeness of the target normed spaces is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.Superposition
open Filter Set
open scoped Topology ContDiff
universe v w
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}

/-- Multiplication by a continuous family of bounded linear operators. -/
def applyFamily : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let a := LinearMap.mk₂ ℝ (fun (L : C(K, E →L[ℝ] F)) (v : C(K, E)) =>
    (⟨fun t => L t (v t), L.continuous.clm_apply v.continuous⟩ : C(K, F)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by intros; ext; simp) (by intros; ext; simp)
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) a 1 fun L v => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg v))).mpr fun t => ?_
  exact ((L t).le_opNorm (v t)).trans
    (mul_le_mul (L.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

@[simp] theorem applyFamily_apply (L : C(K, E →L[ℝ] F)) (v : C(K, E)) (t : K) :
    applyFamily L v t = L t (v t) := rfl

/-- Extending by zero when composition is discontinuous makes the expression
a total function on the ambient normed space. -/
def subst (f : E → F) (u : C(K, E)) : C(K, F) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨_, h⟩ else 0

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem subst_apply (hf : ContinuousOn f U) {u : C(K, E)} (hu : ∀ t, u t ∈ U) (t : K) :
    subst f u t = f (u t) := by
  rw [subst, dite_eq_left (hf.comp_continuous u.continuous hu)]
  rfl

omit [NormedSpace ℝ E] in
/-- A common radius for a pointwise neighbourhood condition near a compact image. -/
theorem tube (u : C(K, E)) {P : E → K → Prop}
    (h : ∀ t, ∀ᶠ z : E × K in 𝓝 (u t, t), P z.1 z.2) :
    ∃ δ > 0, ∀ t, ∀ y ∈ Metric.ball (u t) δ, P y t := by
  have aux : ∀ᶠ d : E in 𝓝 0, ∀ t ∈ (univ : Set K), P (d + u t) t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have c : Continuous (fun p : E × K => (p.1 + u p.2, p.2)) :=
      (continuous_fst.add (u.continuous.comp continuous_snd)).prodMk continuous_snd
    have lim : Tendsto (fun p : E × K => (p.1 + u p.2, p.2)) (𝓝 (0, t)) (𝓝 (u t, t)) := by
      simpa using c.continuousAt (x := (0, t)) |>.tendsto
    exact lim.eventually (h t)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp aux
  refine ⟨δ, hδ, fun t y hy => ?_⟩
  have hd : y - u t ∈ Metric.ball (0 : E) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  simpa using hb hd t (mem_univ t)

omit [NormedSpace ℝ E] in
theorem within (op : IsOpen U) (u : C(K, E)) (hu : ∀ t, u t ∈ U) :
    {v : C(K, E) | ∀ t, v t ∈ U} ∈ 𝓝 u := by
  obtain ⟨δ, hδ, hb⟩ := tube u (P := fun y _ => y ∈ U)
    fun t => continuous_fst.continuousAt.preimage_mem_nhds (op.mem_nhds (hu t))
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun v hv t => hb t (v t) ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
  exact ((v - u).norm_coe_le_norm t).trans_lt hv

theorem derivative (op : IsOpen U) (hf : DifferentiableOn ℝ f U)
    (hd : ContinuousOn (fderiv ℝ f) U) (u : C(K, E)) (hu : ∀ t, u t ∈ U) :
    HasFDerivAt (subst f) (applyFamily (subst (fderiv ℝ f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := tube u
    (P := fun y t => y ∈ U ∧ ‖fderiv ℝ f y - fderiv ℝ f (u t)‖ < ε) (by
      intro t
      have hd₀ := hd.continuousAt (op.mem_nhds (hu t))
      have a : ContinuousAt (fun z : E × K => fderiv ℝ f z.1) (u t, t) :=
        hd₀.comp (f := Prod.fst) (x := (u t, t)) continuous_fst.continuousAt
      have b : ContinuousAt (fun z : E × K => fderiv ℝ f (u z.2)) (u t, t) :=
        hd₀.comp (f := u ∘ Prod.snd) (x := (u t, t)) (u.continuous.comp continuous_snd).continuousAt
      have hU : ∀ᶠ z : E × K in 𝓝 (u t, t), z.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (op.mem_nhds (hu t))
      exact hU.and ((a.sub b).norm.eventually_lt continuousAt_const (by simpa using hε)))
  filter_upwards [Metric.ball_mem_nhds u hδ, within op u hu] with v hv hvU
  rw [Metric.mem_ball, dist_eq_norm] at hv
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  have hy : v t ∈ Metric.ball (u t) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((v - u).norm_coe_le_norm t).trans_lt hv
  rw [sub_apply, sub_apply, subst_apply hf.continuousOn hvU,
    subst_apply hf.continuousOn hu, applyFamily_apply, subst_apply hd hu, sub_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((v - u).norm_coe_le_norm t) hε.le)
  exact (convex_ball (u t) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => hf.differentiableAt (op.mem_nhds (hb t y hy).1))
    (fun y hy => (hb t y hy).2.le) (Metric.mem_ball_self hδ) hy

private theorem step (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (u : C(K, E)) (hu : ∀ t, u t ∈ U) {n : ℕ}
    (h : ContDiffAt ℝ n (subst (fderiv ℝ f)) u) :
    ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (subst f) u := by
  obtain ⟨h₁, h₂⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen op).mp hf
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨applyFamily ∘ subst (fderiv ℝ f),
    ⟨_, within op u hu, fun v hv => derivative op h₁ h₂.continuousOn v hv⟩,
    applyFamily.contDiff.contDiffAt.comp u h⟩

-- The space of derivatives of any positive order has universe max v w.
private theorem finite (op : IsOpen U) (u : C(K, E)) (hu : ∀ t, u t ∈ U)
    {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ContDiffAt ℝ n (subst g) u := by
  induction n generalizing G with
  | zero =>
    obtain ⟨h₁, h₂⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen op).mp hg
    exact contDiffAt_zero.mpr ⟨_, within op u hu, fun v hv =>
      (derivative op h₁ h₂.continuousOn v hv).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    exact step op hg u hu (ih ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp hg).2)

theorem smoothAt (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (u : C(K, E)) (hu : ∀ t, u t ∈ U) :
    ContDiffAt ℝ ∞ (subst f) u := by
  refine contDiffAt_infty.mpr fun n => ?_
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp hf).2
  exact (step op hf u hu (finite op u hu hd n)).of_le (le_self_add)

/-- Smooth local superposition, with pointwise equality on a single
neighbourhood independent of the time parameter. -/
theorem smooth (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (u : C(K, E))
    (hu : ∀ t, u t ∈ U) :
    ∃ S : C(K, E) → C(K, F), ContDiffAt ℝ ∞ S u ∧
      ∀ᶠ v in 𝓝 u, ∀ t, S v t = f (v t) := by
  refine ⟨subst f, smoothAt op hf u hu, ?_⟩
  filter_upwards [within op u hu] with v hv
  exact subst_apply hf.continuousOn hv

end Kahler.Superposition
