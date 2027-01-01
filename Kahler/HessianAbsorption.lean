module

public import Kahler.HolderSpaces.JetCoercivity
public import Kahler.Parabolic.ParabolicData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Closing an a priori parabolic estimate on a finite atlas

Fix the norm comparison constant before choosing the absorption parameter.
The local constants may depend on this parameter and on their charts.
Only the coefficient of the forcing is summed over the charts.
-/
@[expose] public section
namespace Kahler
open Set Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F}

/-- Close a bound with an arbitrarily small multiple of the strong sup norm.
No existence or uniqueness of the parabolic problem is needed. -/
theorem Parabolic.apriori_of_absorption {D : E →L[ℝ] F} {H : ℝ} (hh : 0 ≤ H)
    (bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ v f, Solves ι D 1 0 f v →
      ∀ B M : ℝ, (∀ t ∈ Icc 0 1, ‖f t‖ ≤ B) → (∀ t ∈ Icc 0 1, ‖v t‖ ≤ M) →
      ∀ t ∈ Icc 0 1, ‖v t‖ ≤ H * (ε * M + C * B)) :
    Apriori ι D := by
  let ε := 1 / (2 * (H + 1))
  have he : 0 < ε := by unfold ε; positivity
  have small : H * ε ≤ 1 / 2 := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C,hc,est⟩ := bound ε he
  refine ⟨2 * H * C,by positivity,fun v f sol B hb t ht => ?_⟩
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) sol.cont.norm
  have size := est v f sol B ‖v s‖ hb (fun _ hx => top hx) s hs
  refine (show ‖v t‖ ≤ ‖v s‖ from top ht).trans ?_
  linarith only [size,mul_le_mul_of_nonneg_right small (norm_nonneg (v s))]

namespace ComplexCover.Coordinates
open Little
variable {I κ X : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [CompleteSpace E] {a : ComplexCover I κ X} {r : Realization X F}

theorem apriori_of_hessian (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i))
    (S : F →L[ℝ] C(X,ℝ)) (ev : ∀ f x, S f x = r.ev x f) (D : E →L[ℝ] F)
    (sup : ∀ v f, Solves ι D 1 0 f v → ∀ B : ℝ, (∀ t ∈ Icc 0 1, ‖f t‖ ≤ B) →
      ∀ t ∈ Icc 0 1, ‖S (ι (v t))‖ ≤ ‖S‖ * B)
    (localEst : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ v f, Solves ι D 1 0 f v →
      ∀ B M : ℝ, (∀ t ∈ Icc 0 1, ‖f t‖ ≤ B) → (∀ t ∈ Icc 0 1, ‖v t‖ ≤ M) →
      ∀ t ∈ Icc 0 1, ∀ x y : c.pieces.piece i,
        ‖fderiv ℝ (fderiv ℝ (fun z => r.ev (a.e i z) (ι (v t)))) x.val -
          fderiv ℝ (fderiv ℝ (fun z => r.ev (a.e i z) (ι (v t)))) y.val‖ ≤
          dist x y ^ r.β * (ε * M + C * B)) :
    Apriori ι D := by
  obtain ⟨H,hh,globalEst⟩ := c.bound_of_hessian lip S ev (δ := 1) zero_lt_one
  apply apriori_of_absorption hh
  intro ε he
  choose C hc est using fun i => localEst i ε he
  have sum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hc i
  refine ⟨(∑ i, C i) + ‖S‖,add_nonneg sum (norm_nonneg S),fun v f sol B M hb hm t ht => ?_⟩
  have bp := (norm_nonneg _).trans (hb t ht)
  have mp := (norm_nonneg _).trans (hm t ht)
  have cap := globalEst (v t) (ε * M + (∑ i, C i) * B)
    (add_nonneg (mul_nonneg he.le mp) (mul_nonneg sum bp))
  rw [add_mul, ← add_assoc]
  refine (cap ?_).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sup v f sol B hb t ht)) hh)
  intro i x y _
  have le : C i ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  exact (est i v f sol B M hb hm t ht x y).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right le bp)) (Real.rpow_nonneg dist_nonneg _))

end ComplexCover.Coordinates
end Kahler
