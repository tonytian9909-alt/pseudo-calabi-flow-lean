module

public import Kahler.FamilyPostcomp
import Kahler.FamilyJet
import Kahler.Superposition
import Kahler.DerivativeEval

/-! # Smooth substitution on little Hölder spaces

At the diagonal a local Lipschitz estimate for the outer function
preserves the vanishing of normalized increments. This proves continuity
of each substituted derivative field in the little Hölder norm. Point
evaluations then identify the derivative by integration along segments.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter Set
open scoped Topology ContDiff

universe v w
variable {X : Type*} [MetricSpace X] [CompactSpace X] {β : ℝ}
  {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}

/-- A total function, set to zero if the composition does not belong to
the little Hölder space. -/
def subst (f : E → F) (u : Space β X E) : Space β X F := by
  classical
  exact if h : ∃ v : Space β X F, ∀ x, ev x v = f (ev x u) then h.choose else 0

theorem isOpen_substDomain (op : IsOpen U) :
    IsOpen {u : Space β X E | ∀ x, ev x u ∈ U} :=
  isOpen_iff_mem_nhds.mpr fun u hu =>
    forget.continuous.continuousAt.preimage_mem_nhds (Superposition.within op (forget u) hu)

private theorem subst_spec (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (subst (β := β) (X := X) f) {u | ∀ x, ev x u ∈ U} ∧
    ∀ u : Space β X E, (∀ x, ev x u ∈ U) → ∀ x, ev x (subst f u) = f (ev x u) := by
  let D := {u : Space β X E | ∀ x, ev x u ∈ U}
  have c := Little.continuous_iff.mp (continuous_subtypeVal (p := fun u => u ∈ D))
  have localReg (p : D) (x : X) : FamilyAt β (fun u : D => forget u.val) p x :=
    ⟨c.1.continuousAt, c.2.continuousAt⟩
  have fam (p : D) (x : X) : FamilyAt β (fun u : D => fun z => f (ev z u.val)) p x :=
    (localReg p x).postcomp_of_contDiffAt ((hf.contDiffAt (op.mem_nhds (p.property x))).of_le
      (by simp))
  obtain ⟨v,cv,e⟩ := exists_continuous_family fam
  have eq (u : Space β X E) (hu : u ∈ D) (x : X) : ev x (subst f u) = f (ev x u) := by
    have h : ∃ w : Space β X F, ∀ y, ev y w = f (ev y u) := ⟨v ⟨u,hu⟩,e _⟩
    rw [subst, dite_eq_left h]
    exact h.choose_spec x
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr (cv.congr ?_),eq⟩
  exact fun p => sep _ _ fun x => (e p x).trans (eq p.val p.property x).symm

theorem subst_apply (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {u : Space β X E}
    (hu : ∀ x, ev x u ∈ U) (x : X) : ev x (subst f u) = f (ev x u) :=
  (subst_spec op hf).2 u hu x

theorem continuousOn_subst (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (subst (β := β) (X := X) f) {u | ∀ x, ev x u ∈ U} :=
  (subst_spec op hf).1

/-- A little Hölder field of operators acts pointwise on a field of vectors. -/
def applyFamily : Space β X (E →L[ℝ] F) →L[ℝ] Space β X E →L[ℝ] Space β X F :=
  let a : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  bilinear a.flip

@[simp] theorem ev_applyFamily (L : Space β X (E →L[ℝ] F)) (u : Space β X E) (x : X) :
    ev x (applyFamily L u) = ev x L (ev x u) := rfl

variable [CompleteSpace F]

theorem hasFDerivAt_subst (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (u : Space β X E) (hu : ∀ x, ev x u ∈ U) :
    HasFDerivAt (subst f) (applyFamily (subst (fderiv ℝ f) u)) u := by
  let L := applyFamily (X := X) (β := β) (E := E) (F := F)
  obtain ⟨df,hd⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen op).mp hf
  have dr : ContinuousOn (fun v : Space β X E => applyFamily (subst (fderiv ℝ f) v))
      {v | ∀ x, ev x v ∈ U} :=
    L.continuous.comp_continuousOn (continuousOn_subst (X := X) (β := β) op hd)
  refine hasFDerivAt_of_eval_on (ev (X := X) (β := β) (B := F)) sep
    (isOpen_substDomain (X := X) (β := β) op) dr ?_ hu
  intro p hp x
  have d := (df.differentiableAt (op.mem_nhds (hp x))).hasFDerivAt.comp p
    (ev (β := β) (B := E) x).hasFDerivAt
  refine (d.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ev_applyFamily,
      subst_apply op hd hp]
  · filter_upwards [(isOpen_substDomain (X := X) (β := β) op).mem_nhds hp] with v hv
    exact subst_apply op hf hv x

private theorem subst_step (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (u : Space β X E) (hu : ∀ x, ev x u ∈ U) {n : ℕ}
    (h : ContDiffAt ℝ n (subst (fderiv ℝ f)) u) :
    ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (subst f) u := by
  let L := applyFamily (X := X) (β := β) (E := E) (F := F)
  let S := subst (X := X) (β := β) (fderiv ℝ f)
  have rL : ContDiff ℝ n L := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := Space β X (E →L[ℝ] F)) (F := Space β X E →L[ℝ] Space β X F) L
  have reg : ContDiffAt ℝ n L (S u) := rL.contDiffAt
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨L ∘ S, ?_, reg.comp (f := S) u h⟩
  exact ⟨_, (isOpen_substDomain (X := X) (β := β) op).mem_nhds hu,
    fun v hv => hasFDerivAt_subst op hf v hv⟩

-- All positive-order derivative fields have the same target universe.
private theorem subst_finite (op : IsOpen U) (u : Space β X E) (hu : ∀ x, ev x u ∈ U)
    {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : E → G} (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) : ContDiffAt ℝ n (subst g) u := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨_, (isOpen_substDomain (X := X) (β := β) op).mem_nhds hu,
      continuousOn_subst op hg⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    exact subst_step op hg u hu (ih ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp hg).2)

theorem smoothAt_subst (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (u : Space β X E) (hu : ∀ x, ev x u ∈ U) : ContDiffAt ℝ ∞ (subst f) u := by
  refine contDiffAt_infty.mpr fun n => ?_
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp hf).2
  exact (subst_step op hf u hu (subst_finite op u hu hd n)).of_le (le_self_add)

end Kahler.Little
