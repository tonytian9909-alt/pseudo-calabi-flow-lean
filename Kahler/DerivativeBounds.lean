module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Controlling all ordinary derivatives through a prescribed order

The bounds are pointwise in the base variable. For a bilinear map, the
Leibniz coefficients cost at most 2^k at every order up to k. Compactness
is needed only to bound a fixed smooth coefficient field uniformly.
-/
@[expose] public section
namespace Kahler
open Set
open scoped ContDiff

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {x : E} {f g : E → F} {k : ℕ} {B C : ℝ}

def DerivativeBoundAt (f : E → F) (k : ℕ) (x : E) (B : ℝ) : Prop :=
  ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ B

namespace DerivativeBoundAt

theorem value (h : DerivativeBoundAt f k x B) : ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)

theorem nonneg (h : DerivativeBoundAt f k x B) : 0 ≤ B := (norm_nonneg _).trans h.value

theorem mono (h : DerivativeBoundAt f k x B) {l : ℕ} (hl : l ≤ k) (hb : B ≤ C) :
    DerivativeBoundAt f l x C :=
  fun _ hj => (h _ (hj.trans hl)).trans hb

theorem fderiv (h : DerivativeBoundAt f (k+1) x B) :
    DerivativeBoundAt (_root_.fderiv ℝ f) k x B := by
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hj)

theorem sub (h : DerivativeBoundAt f k x B) (r : DerivativeBoundAt g k x C)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    DerivativeBoundAt (f - g) k x (B + C) := by
  intro j hj
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h j hj) (r j hj))

theorem comp_left (h : DerivativeBoundAt f k x B) (L : F →L[ℝ] G)
    (hf : ContDiffAt ℝ ∞ f x) : DerivativeBoundAt (L ∘ f) k x (‖L‖ * B) :=
  fun j hj => (L.norm_iteratedFDeriv_comp_left hf (by simp)).trans
    (mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _))

variable {U K : Set E}

theorem bilinear {z : E → G} (h : DerivativeBoundAt f k x B)
    (r : DerivativeBoundAt z k x C) (A : F →L[ℝ] G →L[ℝ] H)
    (op : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hz : ContDiffOn ℝ ∞ z U) :
    DerivativeBoundAt (fun y => A (f y) (z y)) k x (‖A‖ * (2^k * B * C)) := by
  intro j hj
  have est := A.norm_iteratedFDerivWithin_le_of_bilinear hf hz op.uniqueDiffOn hx
    (n := j) (by simp)
  simp only [fun n => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) n op hx,
    fun n => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := z) n op hx,
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) _ op hx] at est
  apply est.trans
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h i (le.trans hj)) (Nat.cast_nonneg _))
        (r _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h.nonneg)
    _ = 2^j * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) h.nonneg) r.nonneg

theorem on_compact (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (comp : IsCompact K) (inside : K ⊆ U) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, DerivativeBoundAt f k x B := by
  have bound (i : Fin (k+1)) : ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i.val f x‖ ≤ B :=
    comp.exists_bound_of_continuousOn fun x hx =>
      ((hf.contDiffAt (op.mem_nhds (inside hx))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
  choose C le using bound
  obtain ⟨D,hD⟩ := (finite_range C).bddAbove
  refine ⟨max 0 D,le_max_left _ _,fun x hx j hj => ?_⟩
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (le i x hx).trans ((hD (mem_range_self i)).trans (le_max_right _ _))

end DerivativeBoundAt
end Kahler
