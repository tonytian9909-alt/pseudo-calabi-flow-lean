module

public import Kahler.FamilyJet
public import Kahler.FamilyComp
public import Kahler.HolderSpaces.LittleOperator
import Kahler.DerivativeEval

/-! # Joint regularity on a compact slice and parameter derivatives

Compactness supplies a common neighbourhood in the parameter for each
finite order separately. Differentiating the field only uses point
evaluation and the continuous lift of its partial derivative.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Function Filter
open scoped Topology ContDiff

universe u v
variable {P : Type u} {W : Type*} {B : Type v}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {β : ℝ} (hb : 0 < β) (lt : β < 1) {K : Set W} [CompactSpace ↥K]
  {f : P → W → B} {p : P}

private def sliceField (β : ℝ) (K : Set W) (f : P → W → B) (q : P) : Space β ↥K B := by
  classical
  exact if h : ∃ v : Space β ↥K B, ∀ z : K, ev z v = f q z then h.choose else 0

private theorem joint_one (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x)) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ContDiffAt ℝ 1 (uncurry f) (q,x) := by
  have compact : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  apply compact.eventually_forall_of_forall_eventually
  intro x hx
  exact ((h x hx).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)

include hb lt in
private theorem local_field (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x)) :
    ContDiffAt ℝ 0 (sliceField β K f) p ∧
      ∀ᶠ q in 𝓝 p, ∀ z : K, ev z (sliceField β K f q) = f q z := by
  let U := {q | ∀ x ∈ K, ContDiffAt ℝ 1 (uncurry f) (q,x)}
  have near : U ∈ 𝓝 p := joint_one h
  have fam (q : U) (x : W) (hx : x ∈ K) : FamilyAt β (fun r : U => f r.val) q x := by
    have c := FamilyAt.of_contDiffAt (f := f) hb lt (q.property x hx)
    have a : Continuous (fun z : U × W => (z.1.val,z.2)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
    have b : Continuous (fun z : U × W × W => (z.1.val,z.2)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
    exact ⟨c.value.comp_of_eq a.continuousAt rfl, c.inc.comp_of_eq b.continuousAt rfl⟩
  obtain ⟨g,c,e⟩ := exists_continuous_family_on fam
  have eq (q : U) (z : K) : ev z (sliceField β K f q) = f q z := by
    have ok : ∃ v : Space β ↥K B, ∀ y : K, ev y v = f q y := ⟨g q,e q⟩
    rw [sliceField, dite_eq_left ok]
    exact ok.choose_spec z
  refine ⟨contDiffAt_zero.mpr ⟨U,near,continuousOn_iff_continuous_domRestrict.mpr ?_⟩,
    eventually_of_mem near (fun q hq => eq ⟨q,hq⟩)⟩
  exact c.congr fun q => sep _ _ fun z => (e q z).trans (eq q z).symm

private def partialField (f : P → W → B) (p : P) (x : W) :=
  fderiv ℝ (fun q => f q x) p

omit [CompactSpace ↥K] in
private theorem joint_partial (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x)) :
    ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry (partialField f)) (p,x) := by
  intro x hx
  apply ContDiffAt.fderiv (f := fun z : P × W => fun q => f q z.2) (g := Prod.fst)
    _ contDiffAt_fst (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  exact (h x hx).comp ((p,x),p) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

variable [CompleteSpace B]

private theorem lift_deriv (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x))
    {u : P → Space β ↥K B} {L : P → P →L[ℝ] Space β ↥K B}
    (e : ∀ᶠ q in 𝓝 p, ∀ z : K, ev z (u q) = f q z)
    (de : ∀ᶠ q in 𝓝 p, ∀ z : K, (ev z).comp (L q) = partialField f q z)
    (dc : ContDiffAt ℝ 0 L p) :
    ∃ U ∈ 𝓝 p, ∀ q ∈ U, HasFDerivAt u (L q) q := by
  obtain ⟨V,hV,ct⟩ := contDiffAt_zero.mp dc
  obtain ⟨U,sub,op,hp⟩ := mem_nhds_iff.mp (inter_mem hV (e.and (de.and (joint_one h))))
  refine ⟨U,op.mem_nhds hp,fun r hr => ?_⟩
  refine hasFDerivAt_of_eval_on (ev (β := β) (X := ↥K) (B := B)) sep op
    (ct.mono fun _ hx => (sub hx).1) ?_ hr
  intro q hq z
  obtain ⟨_,val,df⟩ := (sub hq).2
  have d₁ : DifferentiableAt ℝ (fun r => f r z) q :=
    ((df z z.property).comp (f := fun r => (r,z.val)) q
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one
  rw [val z]
  refine d₁.hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [op.mem_nhds hq] with r hr using (sub hr).2.1 z

include hb lt

private theorem slice_step (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x)) {n : ℕ}
    (d : ContDiffAt ℝ n (sliceField β K (partialField f)) p) :
    ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (sliceField β K f) p := by
  let D := applyField (X := ↥K) (β := β) (E := P) (F := B)
  let L := D ∘ sliceField β K (partialField f)
  have dD : ContDiff ℝ n D := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := Space β ↥K (P →L[ℝ] B)) (F := P →L[ℝ] Space β ↥K B) D
  have reg : ContDiffAt ℝ n L p := dD.contDiffAt.comp p d
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨L, lift_deriv h (local_field hb lt h).2 ?_ (reg.of_le zero_le),reg⟩
  filter_upwards [(local_field hb lt (joint_partial h)).2] with q eq
  intro z
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun (eq z) w

private theorem slice_finite {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : P → W → G}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry g) (p,x)) (n : ℕ) :
    ContDiffAt ℝ n (sliceField β K g) p := by
  induction n generalizing G with
  | zero => rw [Nat.cast_zero]; exact (local_field hb lt h).1
  | succ n ih =>
    rw [Nat.cast_succ]
    exact slice_step hb lt h (ih (joint_partial h))

theorem smoothAt_of_joint (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry f) (p,x)) :
    ∃ g : P → Space β ↥K B, ContDiffAt ℝ ∞ g p ∧
      ∀ᶠ q in 𝓝 p, ∀ z : K, ev z (g q) = f q z := by
  refine ⟨sliceField β K f, contDiffAt_infty.mpr fun n => ?_, (local_field hb lt h).2⟩
  exact (slice_step hb lt h (slice_finite hb lt (joint_partial h) n)).of_le le_self_add

end Kahler.Little
