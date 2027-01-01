module

public import Kahler.ManifoldSmoothing
public import Kahler.ComplexHessian
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Coordinate derivatives on compact pieces of a smooth manifold

Use the operator norms of the real Fréchet derivatives of pullbacks,
including every direction in a patch. Compactness makes each supremum
finite. No chart is assumed to remain regular beyond its own piece.
-/
@[expose] public section
noncomputable section
namespace Kahler
open scoped Manifold ContDiff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [MetricSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}

/-- A parametrization, smooth near a prescribed compact subset of its
coordinate space. The map outside this subset need not be smooth. -/
structure CompactPatch (I : ModelWithCorners ℝ E H) (X : Type*)
    [MetricSpace X] [ChartedSpace H X] where
  param : E → X
  carrier : Set E
  compact : IsCompact carrier
  smooth : ∀ y ∈ carrier, ContMDiffAt 𝓘(ℝ, E) I 2 param y

namespace CompactPatch
variable (P : CompactPatch I X)

theorem pullback (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) {y : E} (hy : y ∈ P.carrier) :
    ContDiffAt ℝ 2 (f ∘ P.param) y := by
  exact ((f.contMDiff.contMDiffAt.of_le (by simp)).comp y (P.smooth y hy)).contDiffAt

/-- Pull back, take the k-th derivative, and restrict it to the compact
coordinate set. The derivatives are ambient, even at its boundary. -/
def derivative (k : ℕ) (hk : k ≤ 2) :
    C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] C(P.carrier, E [×k]→L[ℝ] ℝ) where
  toFun f := ⟨fun y => iteratedFDeriv ℝ k (f ∘ P.param) y.val,
    continuous_iff_continuousAt.mpr fun y =>
      ((P.pullback f y.property).continuousAt_iteratedFDeriv
        (by exact_mod_cast hk)).comp continuous_subtypeVal.continuousAt⟩
  map_add' f g := by
    refine ContinuousMap.ext fun y => ?_
    exact iteratedFDeriv_add_apply (i := k)
      ((P.pullback f y.property).of_le (by exact_mod_cast hk))
      ((P.pullback g y.property).of_le (by exact_mod_cast hk))
  map_smul' r f := by
    refine ContinuousMap.ext fun y => ?_
    exact iteratedFDeriv_const_smul_apply (i := k) (a := r)
      ((P.pullback f y.property).of_le (by exact_mod_cast hk))

/-- Supremum of the operator norm on one compact piece. -/
def order (k : ℕ) (hk : k ≤ 2) : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  letI : CompactSpace P.carrier := isCompact_iff_compactSpace.mp P.compact
  (normSeminorm ℝ C(P.carrier, E [×k]→L[ℝ] ℝ)).comp (P.derivative k hk)

theorem order_one {k : ℕ} (hk : k ≤ 2) (hp : k ≠ 0) : P.order k hk 1 = 0 := by
  have h : P.derivative k hk 1 = 0 := by
    refine ContinuousMap.ext fun y => ?_
    change iteratedFDeriv ℝ k (fun _ : E => (1 : ℝ)) y.val = 0
    rw [iteratedFDeriv_const_of_ne hp]
    rfl
  unfold order
  rw [Seminorm.comp_apply, h, map_zero]

theorem norm_le_order {k : ℕ} (hk : k ≤ 2) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    {y : E} (hy : y ∈ P.carrier) :
    ‖iteratedFDeriv ℝ k (f ∘ P.param) y‖ ≤ P.order k hk f := by
  let : CompactSpace P.carrier := isCompact_iff_compactSpace.mp P.compact
  exact (P.derivative k hk f).norm_coe_le_norm ⟨y, hy⟩

/-- Maximum of the first and second derivative costs on one
coordinate piece. -/
def derivatives : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  P.order 1 (by decide) ⊔ P.order 2 le_rfl

@[simp] theorem derivatives_one : P.derivatives 1 = 0 := by
  simp only [derivatives, Seminorm.sup_apply, order_one P _ one_ne_zero,
    order_one P _ (by decide : 2 ≠ 0), max_self]

variable {ι : Type*} [Fintype ι] (A : ι → CompactPatch I X)

/-- The maximum over the finite family, without a factor counting
overlaps. Applications choose a family whose images cover the manifold. -/
def seminorm : Seminorm ℝ C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ :=
  Finset.univ.sup (fun i => (A i).derivatives)

@[simp] theorem seminorm_one : seminorm A 1 = 0 := by
  classical
  unfold seminorm
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sup_insert, Seminorm.sup_apply, derivatives_one, ih, max_self]

theorem derivatives_le (i : ι) : (A i).derivatives ≤ seminorm A :=
  Finset.le_sup (f := fun j => (A j).derivatives) (Finset.mem_univ i)

theorem first_le (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E} (hy : y ∈ (A i).carrier) :
    ‖fderiv ℝ (f ∘ (A i).param) y‖ ≤ seminorm A f := by
  rw [← norm_iteratedFDeriv_one]
  exact ((A i).norm_le_order (by decide : 1 ≤ 2) f hy).trans
    (Seminorm.le_def.mp (le_sup_left.trans (derivatives_le A i)) f)

theorem second_le (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E} (hy : y ∈ (A i).carrier) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ (A i).param)) y‖ ≤ seminorm A f := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact ((A i).norm_le_order (le_refl 2) f hy).trans
    (Seminorm.le_def.mp (le_sup_right.trans (derivatives_le A i)) f)

theorem first_component (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E} (hy : y ∈ (A i).carrier)
    (v : E) :
    |fderiv ℝ (f ∘ (A i).param) y v| ≤ seminorm A f * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (f ∘ (A i).param) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (first_le A f i hy) (norm_nonneg _))

theorem second_component (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E} (hy : y ∈ (A i).carrier)
    (v w : E) :
    |fderiv ℝ (fderiv ℝ (f ∘ (A i).param)) y v w| ≤ seminorm A f * ‖v‖ * ‖w‖ := by
  let B := fderiv ℝ (fderiv ℝ (f ∘ (A i).param)) y
  rw [← Real.norm_eq_abs]
  exact ((B v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (second_le A f i hy) (norm_nonneg _)))
    (norm_nonneg _))

section Complex
open ComplexHessian Filter
open scoped Topology

private theorem pair_norm {a b c : ℂ} {D : ℝ} (hc : ‖c‖ = 1)
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) :
    ‖(2:ℂ)⁻¹ * (a + c * b)‖ ≤ D := by
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  have h := norm_add_le a (c * b)
  rw [norm_mul, hc, one_mul] at h
  rw [inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2), two_mul]
  exact h.trans (add_le_add ha hb)

private theorem real_fderiv {g : E → ℝ} {z : E} (h : DifferentiableAt ℝ g z) (v : E) :
    fderiv ℝ (fun x => (g x : ℂ)) z v = (fderiv ℝ g z v : ℂ) :=
  DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv v

private def anti (u v : E) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • ((Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ u)) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v)))

private theorem dbar_fderiv {g : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 g z) (u v w : E) :
    fderiv ℝ (dbar u v (fun x => (g x : ℂ))) z w =
      (2:ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ g) z w u : ℂ) +
        Complex.I * (fderiv ℝ (fderiv ℝ g) z w v : ℂ)) := by
  have he : dbar u v (fun x => (g x : ℂ)) =ᶠ[𝓝 z] anti u v ∘ fderiv ℝ g := by
    filter_upwards [h.eventually (by simp)] with y hy
    rw [dbar_eq, dir, real_fderiv (hy.differentiableAt (by norm_num)),
      real_fderiv (hy.differentiableAt (by norm_num))]
    rfl
  rw [he.fderiv_eq]
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun ((anti u v).hasFDerivAt.comp z hd.hasFDerivAt).fderiv w

/-- A frame bound at a single point suffices. No derivatives of the
chosen frame appear. -/
theorem dz_le (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E} (hy : y ∈ (A i).carrier)
    {u v : E} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖dz u v (fun z => (f ((A i).param z) : ℂ)) y‖ ≤ seminorm A f * M := by
  have h : DifferentiableAt ℝ (fun z => f ((A i).param z)) y :=
    ((A i).pullback f hy).differentiableAt (by norm_num)
  have bound (w : E) (hw : ‖w‖ ≤ M) :
      ‖fderiv ℝ (fun z => (f ((A i).param z) : ℂ)) y w‖ ≤ seminorm A f * M := by
    rw [real_fderiv h, Complex.norm_real, Real.norm_eq_abs]
    exact (first_component A f i hy w).trans (mul_le_mul_of_nonneg_left hw (apply_nonneg _ _))
  rw [dz_eq, dir]
  exact pair_norm (by simp) (bound u hu) (bound v hv)

theorem metric_le {κ : Type*} (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (i : ι) {y : E}
    (hy : y ∈ (A i).carrier) {U V : κ → E} {M : ℝ}
    (hu : ∀ j, ‖U j‖ ≤ M) (hv : ∀ j, ‖V j‖ ≤ M) (j k : κ) :
    ‖metric U V (fun z => (f ((A i).param z) : ℂ)) j k y‖ ≤ seminorm A f * M * M := by
  let g := f ∘ (A i).param
  have bound (w : E) (hw : ‖w‖ ≤ M) :
      ‖fderiv ℝ (dbar (U k) (V k) (fun z => (g z : ℂ))) y w‖ ≤ seminorm A f * M * M := by
    have dh (t : E) (ht : ‖t‖ ≤ M) :
        ‖(fderiv ℝ (fderiv ℝ g) y w t : ℂ)‖ ≤ seminorm A f * M * M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (second_component A f i hy w t).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hw (apply_nonneg _ _)) ht (norm_nonneg _)
        (mul_nonneg (apply_nonneg _ _) ((norm_nonneg w).trans hw)))
    rw [dbar_fderiv ((A i).pullback f hy)]
    exact pair_norm Complex.norm_I (dh _ (hu k)) (dh _ (hv k))
  rw [metric, dz_eq, dir]
  exact pair_norm (by simp) (bound _ (hu j)) (bound _ (hv j))

end Complex

/-- Every compact smooth manifold modeled on a whole normed space admits
finite compact pieces cut from its original inverse charts. -/
theorem exists_cover (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    ∃ t : Finset M, ∃ A : t → CompactPatch 𝓘(ℝ, E) M,
      (∀ i, (A i).param = (chartAt E i.val).symm ∧ (A i).carrier ⊆ (chartAt E i.val).target) ∧
      ∀ x : M, ∃ i, ∃ y ∈ (A i).carrier, (A i).param y = x := by
  have localCover (x : M) : ∃ K : Set M, K ∈ nhds x ∧ IsClosed K ∧ K ⊆ (chartAt E x).source :=
    exists_mem_nhds_isClosed_subset ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  choose K hK hc hs using localCover
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ => hK x)
  have htarget (x : M) : chartAt E x '' K x ⊆ (chartAt E x).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact (chartAt E x).map_source (hs x hy)
  let P (x : M) : CompactPatch 𝓘(ℝ, E) M :=
    { param := (chartAt E x).symm
      carrier := chartAt E x '' K x
      compact := (hc x).isCompact.image_of_continuousOn
        ((chartAt E x).continuousOn.mono (hs x))
      smooth := fun _ hy => ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
        ((chartAt E x).open_target.mem_nhds (htarget x hy))).of_le (by simp) }
  refine ⟨t, fun i => P i.val, fun i => ⟨rfl, htarget i.val⟩, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, chartAt E i x, ⟨x, hx, rfl⟩, (chartAt E i).left_inv (hs i hx)⟩

end CompactPatch

variable [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold I ∞ X]

/-- One radius, independent of the function and the coordinate piece. -/
theorem SmoothingScale.of_patches {ι : Type*} [Fintype ι] (A : ι → CompactPatch I X)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {w : ℝ → ℝ} (hw : Modulus w) :
    ∃ s : SmoothingScale w δ, s.r < ρ ∧ s.W s.r = δ ∧
      s.Smooths (fun a : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑a) (CompactPatch.seminorm A) :=
  SmoothingScale.of_partition I _ (CompactPatch.seminorm_one A) hδ hρ hw

end Kahler
