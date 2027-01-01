module

public import Kahler.Covariant.CovariantBounds
public import Kahler.RealMetricFrame
public import Kahler.FrameTensorNorm
public import Kahler.Christoffel
import Mathlib.Tactic.Choose

/-! # Compact comparison with the background covariant norm

The tensor may be a fixed linear image of the input, for example the
real bilinear form of a Hermitian matrix field. The metric and compact
set are chosen before the input and its common derivative bound.
-/
@[expose] public section
noncomputable section
namespace Kahler.Covariant
open Module Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {U K : Set E}
  {B : E → E →L[ℝ] E →L[ℝ] ℝ}

open scoped TensorNorms

/-- The pointwise Hilbert–Schmidt norm in a given background frame. -/
def normInFrame (B : E → E →L[ℝ] E →L[ℝ] ℝ) (T : E → Tensor E m)
    (k : ℕ) (x : E) (e : Fin (finrank ℝ E) → E) : ℝ :=
  frameNorm (iterated (christoffel B) T k x) e

variable (op : IsOpen U) (reg : ContDiffOn ℝ ∞ B U)
  (pos : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < B x v v)
  (comp : IsCompact K) (inside : K ⊆ U)
include op reg pos comp inside

theorem normInFrame_bound (L : F →L[ℝ] Tensor E m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, ContDiffOn ℝ ∞ f U → ∀ x ∈ K, ∀ A,
      DerivativeBoundAt f k x A → ∀ e, IsFrame (B x) e →
        normInFrame B (L ∘ f) k x e ≤ C * A := by
  have conn : ContDiffOn ℝ ∞ (christoffel B) U := fun x hx =>
    (contDiffAt_christoffel (pos x hx)
      ((reg.contDiffAt (op.mem_nhds hx)).of_le (by simp))).contDiffWithinAt
  obtain ⟨R,hr,bound⟩ := iterated_bound op conn comp inside m k 0
  obtain ⟨D,hd,frame⟩ := uniform_frameNorm_bound (finrank ℝ E) (m+k) comp
    (reg.continuousOn.mono inside) (fun x hx => pos x (inside hx))
  refine ⟨D * (R * ‖L‖),mul_nonneg hd.le (mul_nonneg hr (norm_nonneg _)),?_⟩
  intro f sm x hx A cap e he
  have h : DerivativeBoundAt (L ∘ f) (0+k) x (‖L‖ * A) := by
    rw [zero_add]
    exact cap.comp_left L (sm.contDiffAt (op.mem_nhds (inside hx)))
  have est := (bound _ (L.contDiff.comp_contDiffOn sm) x hx _ h).value
  have unit : ∀ i, B x (e i) (e i) = 1 := fun i => (he i i).trans (ite_eq_left rfl)
  rw [mul_assoc D, mul_assoc R]
  exact (frame x hx e unit _).trans (mul_le_mul_of_nonneg_left est hd.le)

theorem normInFrame_through (L : F →L[ℝ] Tensor E m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, ContDiffOn ℝ ∞ f U → ∀ x ∈ K, ∀ A,
      DerivativeBoundAt f k x A → ∀ e, IsFrame (B x) e → ∀ j ≤ k,
        normInFrame B (L ∘ f) j x e ≤ C * A := by
  choose C _ est using fun i : Fin (k+1) =>
    normInFrame_bound op reg pos comp inside L i.val
  obtain ⟨D,le⟩ := (finite_range C).bddAbove
  refine ⟨max 0 D,le_max_left _ _,fun f sm x hx A cap e he j hj => ?_⟩
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (est i f sm x hx A (cap.mono hj le_rfl) e he).trans
    (mul_le_mul_of_nonneg_right ((le (mem_range_self i)).trans (le_max_right _ _)) cap.nonneg)

end Kahler.Covariant
