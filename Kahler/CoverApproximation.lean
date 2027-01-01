module

public import Kahler.CoverAtlas
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Spatial test functions and compact pieces of a complex cover

The seminorm measures the components of ∂f and ∂∂̄f directly in the
original charts. Its definition needs neither a metric potential nor
a choice of normal coordinates. Only two real derivatives are used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open ComplexCoordinates ComplexHessian ScalarHessian
open PotentialChart (complexify smooth_complexify)
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

/-- The test space for real scalar estimates of order at most two. -/
def Test : Submodule ℝ (M → ℝ) where
  carrier := {f | ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source}
  zero_mem' _ := contDiffOn_const
  add_mem' hf hg i := (hf i).add (hg i)
  smul_mem' _ _ hf i := contDiffOn_const.mul (hf i)

abbrev val (f : a.Test) : M → ℝ := f.1

theorem smooth (f : a.Test) (i : κ) :
    ContDiffOn ℝ 2 (a.val f ∘ a.e i) (a.e i).source := f.2 i

theorem continuous_val (f : a.Test) : Continuous (a.val f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((a.e _).continuousAt_iff_continuousAt_comp_right (a.mem x)).mpr
  exact (a.smooth f _).continuousOn.continuousAt ((a.e _).open_source.mem_nhds (a.point_mem x))

def constant (c : ℝ) : a.Test := ⟨fun _ => c, fun _ => contDiffOn_const⟩

namespace Partition
variable {a} [Fintype κ] (w : a.Partition)

def piece (i : κ) := (a.e i).symm '' tsupport (w.w i)

theorem piece_subset (i : κ) : w.piece i ⊆ (a.e i).source := by
  rintro _ ⟨x, hx, rfl⟩
  exact (a.e i).map_target (w.support i hx)

theorem piece_cover (x : M) : ∃ i, ∃ y ∈ w.piece i, a.e i y = x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((w.one x).trans_ne one_ne_zero)
  have hs := subset_tsupport (w.w i) (Function.mem_support.mpr hi)
  exact ⟨i, _, ⟨x, hs, rfl⟩, (a.e i).right_inv (w.support i hs)⟩

theorem piece_compact [CompactSpace M] (i : κ) : IsCompact (w.piece i) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((a.e i).continuousOn_symm.mono (w.support i))

variable [DecidableEq ι]

/-- Index the two derivative orders by a single finite type. -/
def component (g : (ι → ℂ) → ℂ) (y : ι → ℂ) : ι ⊕ (ι × ι) → ℂ
  | .inl j => grad X Y g y j
  | .inr (j,k) => gram X Y g y j k

private theorem component_linear {y : ι → ℂ} {f g : (ι → ℂ) → ℂ}
    (s t : ℂ) (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (j : ι ⊕ (ι × ι)) :
    component (fun z => s * f z + t * g z) y j =
      s * component f y j + t * component g y j := by
  rcases j with j | ⟨j,k⟩
  · exact grad_linear X Y s t (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) j
  · exact metric_linear X Y s t hf hg j k

omit [DecidableEq ι] in
private theorem test_at (f : a.Test) (i : κ) (y : w.piece i) :
    ContDiffAt ℝ 2 (complexify (a.val f ∘ a.e i)) y.val :=
  (smooth_complexify (a.smooth f i)).contDiffAt
    ((a.e i).open_source.mem_nhds (w.piece_subset i y.property))

def derivative (i : κ) : a.Test →ₗ[ℝ] C(w.piece i, ι ⊕ (ι × ι) → ℂ) where
  toFun f := ⟨fun y => component (complexify (a.val f ∘ a.e i)) y.val, by
    refine continuous_pi fun j => continuous_iff_continuousAt.mpr fun y => ?_
    have d := w.test_at f i y
    rcases j with j | ⟨j,k⟩
    · exact (contDiff_dz (X j) (Y j) d (m := 1) (by norm_num)).continuousAt.comp
        continuous_subtypeVal.continuousAt
    · exact (contDiff_metric X Y d (m := 0) (by norm_num) j k).continuousAt.comp
        continuous_subtypeVal.continuousAt⟩
  map_add' f g := by
    refine ContinuousMap.ext fun y => funext fun j => ?_
    have h : complexify (a.val (f+g) ∘ a.e i) =
        fun z => 1 * complexify (a.val f ∘ a.e i) z + 1 * complexify (a.val g ∘ a.e i) z := by
      funext z
      simp [complexify, val]
    change component (complexify (a.val (f+g) ∘ a.e i)) y.val j = _
    rw [h, component_linear _ _ (w.test_at f i y) (w.test_at g i y), one_mul, one_mul]
    rfl
  map_smul' r f := by
    refine ContinuousMap.ext fun y => funext fun j => ?_
    have h : complexify (a.val (r • f) ∘ a.e i) =
        fun z => (r : ℂ) * complexify (a.val f ∘ a.e i) z +
          0 * complexify (a.val f ∘ a.e i) z := by
      funext z
      simp [complexify, val]
    change component (complexify (a.val (r • f) ∘ a.e i)) y.val j = _
    rw [h, component_linear _ _ (w.test_at f i y) (w.test_at f i y), zero_mul,
      add_zero, ← Complex.real_smul]
    rfl

variable [CompactSpace M]

def cost (i : κ) : Seminorm ℝ a.Test :=
  letI : CompactSpace (w.piece i) := isCompact_iff_compactSpace.mp (w.piece_compact i)
  (normSeminorm ℝ C(w.piece i, ι ⊕ (ι × ι) → ℂ)).comp (w.derivative i)

/-- A single bound in every original chart, without an overlap factor. -/
def seminorm : Seminorm ℝ a.Test := Finset.univ.sup w.cost

theorem seminorm_constant (c : ℝ) : w.seminorm (a.constant c) = 0 := by
  have he (i : κ) : w.derivative i (a.constant c) = 0 := by
    refine ContinuousMap.ext fun y => funext fun j => ?_
    change component (fun _ => (c : ℂ)) y.val j = 0
    rcases j with j | ⟨j,k⟩
    · simp [component, grad, dz]
    · change dz (X j) (Y j) (dbar (X k) (Y k) (fun _ => (c : ℂ))) y.val = 0
      have hc : dbar (X k) (Y k) (fun _ => (c : ℂ)) = 0 := by
        funext z
        simp [dbar]
      simp [hc, dz]
  have hz (i : κ) : w.cost i (a.constant c) = 0 := by
    unfold cost
    rw [Seminorm.comp_apply, he, map_zero]
  classical
  unfold seminorm
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sup_insert, Seminorm.sup_apply, hz, ih, max_self]

theorem component_le (f : a.Test) (i : κ) {y : ι → ℂ} (hy : y ∈ w.piece i)
    (j : ι ⊕ (ι × ι)) :
    ‖component (complexify (a.val f ∘ a.e i)) y j‖ ≤ w.seminorm f := by
  let : CompactSpace (w.piece i) := isCompact_iff_compactSpace.mp (w.piece_compact i)
  let z : w.piece i := ⟨y, hy⟩
  have hc : w.cost i ≤ w.seminorm := Finset.le_sup (f := w.cost) (Finset.mem_univ i)
  exact (norm_le_pi_norm (w.derivative i f z) j).trans
    (((w.derivative i f).norm_coe_le_norm z).trans (Seminorm.le_def.mp hc f))

theorem dz_le (f : a.Test) (i : κ) {y : ι → ℂ} (hy : y ∈ w.piece i) (j : ι) :
    ‖dz (X j) (Y j) (complexify (a.val f ∘ a.e i)) y‖ ≤ w.seminorm f :=
  w.component_le f i hy (.inl j)

theorem gram_le (f : a.Test) (i : κ) {y : ι → ℂ} (hy : y ∈ w.piece i) (j k : ι) :
    ‖gram X Y (complexify (a.val f ∘ a.e i)) y j k‖ ≤ w.seminorm f :=
  w.component_le f i hy (.inr (j,k))

end Partition
end Kahler.ComplexCover
