module

public import Kahler.DerivativeBounds
public import Kahler.TensorDerivative
import Mathlib.Tactic.Positivity

/-! # Local bounds for iterated covariant derivatives

A fixed smooth connection on an open set determines comparison constants
on each compact subset. The order, tensor rank and number of ordinary
derivatives to be retained are fixed before the tensor field is chosen.
In particular, its bound may depend on the point and on a time parameter.
-/
@[expose] public section
noncomputable section
namespace Kahler.Covariant
open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U K : Set E} {x : E} {m : ℕ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {T : E → Tensor E m}

open scoped TensorNorms

theorem derivative_smooth (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (sm : ContDiffOn ℝ ∞ T U) : ContDiffOn ℝ ∞ (derivative Γ T) U := by
  have h := ((correction E m).contDiff.comp_contDiffOn reg).clm_apply sm
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm.contDiff.comp_contDiffOn
    ((sm.fderiv_of_isOpen op (by simp)).sub h)

theorem iterated_smooth (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (sm : ContDiffOn ℝ ∞ T U) (k : ℕ) : ContDiffOn ℝ ∞ (iterated Γ T k) U := by
  induction k with
  | zero => exact sm
  | succ k ih => exact derivative_smooth op reg ih

/-- One ordinary derivative and a bilinear lower-order term suffice. -/
theorem derivative_bound (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (sm : ContDiffOn ℝ ∞ T U) (hx : x ∈ U) {j : ℕ} {A B : ℝ}
    (coeff : DerivativeBoundAt Γ j x A) (cap : DerivativeBoundAt T (j+1) x B) :
    DerivativeBoundAt (derivative Γ T) j x (B + (m : ℝ) * (2^j * A * B)) := by
  let R := fun y => correction E m (Γ y) (T y)
  have hr : ContDiffOn ℝ ∞ R U :=
    ((correction E m).contDiff.comp_contDiffOn reg).clm_apply sm
  have r := coeff.bilinear (cap.mono (Nat.le_succ j) le_rfl) (correction E m) op hx reg sm
  have bound := cap.fderiv.sub r ((sm.fderiv_of_isOpen op (by simp)).contDiffAt
    (op.mem_nhds hx)) (hr.contDiffAt (op.mem_nhds hx))
  intro i hi
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) ℝ).symm
  change ‖iteratedFDeriv ℝ i (L ∘ (fderiv ℝ T - R)) x‖ ≤ _
  rw [L.norm_iteratedFDeriv_comp_left]
  exact (bound i hi).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (norm_correction_le E m) (mul_nonneg (mul_nonneg (by positivity) coeff.nonneg) cap.nonneg)))

/-- Each covariant derivative costs exactly one available derivative.
All lower-order norms use the same prefactor. -/
theorem iterated_bound (op : IsOpen U) (reg : ContDiffOn ℝ ∞ Γ U)
    (comp : IsCompact K) (inside : K ⊆ U) (m k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : E → Tensor E m, ContDiffOn ℝ ∞ T U →
      ∀ x ∈ K, ∀ B, DerivativeBoundAt T (j+k) x B →
        DerivativeBoundAt (iterated Γ T k) j x (C * B) := by
  induction k generalizing j with
  | zero =>
    refine ⟨1,zero_le_one,fun T _ x _ B cap => ?_⟩
    rw [one_mul]
    exact cap
  | succ k ih =>
    obtain ⟨A,ha,bound⟩ := DerivativeBoundAt.on_compact op reg comp inside j
    obtain ⟨D,hd,step⟩ := ih (j+1)
    refine ⟨D + ((m+k : ℕ) : ℝ) * (2^j * A * D), by positivity, ?_⟩
    intro T sm x hx B cap
    rw [show j + k.succ = j+1+k by omega] at cap
    rw [add_mul,iterated_succ]
    simpa only [mul_assoc] using derivative_bound op reg (iterated_smooth op reg sm k)
      (inside hx) (bound x hx) (step T sm x hx B cap)

end Kahler.Covariant
